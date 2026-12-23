/-
Paths from a late datum to its images on two models of a bordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CarriedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Models
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.PathSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Squares
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CylindricalData

/-!
# One late datum on two models

Two isomorphic bordisms have symmetries which correspond to each other.  A metric with a late
perturbation on the one bordism is carried to the other one, and so are its images under the
symmetries.  Then paths from the datum to its images have the same numbers of solutions on both
bordisms, up to a common sign.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsIsomorphism.exists_isPathNumber`: **the numbers agree**.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A path from the metric of the frames to another metric. -/
private theorem exists_metricPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {G : T.Stretch}
    (hG : ∀ x, (G.toFun x).PosDef) : ∃ g : Unit × ℝ → T.Stretch, MetricFrame.IsSmoothFamily g ∧
      (∀ l x, ((g l).toFun x).PosDef) ∧ (∀ l x, G.toFun x = 1 → (g l).toFun x = 1) ∧
        (∀ l, l.2 ≤ 0 → g l = 1) ∧ ∀ l, 1 / 2 ≤ l.2 → g l = G := by
  let ψ (l : Unit × ℝ) : Icc (0 : ℝ) 1 := ⟨Real.smoothTransition (2 * l.2),
    Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (x : M) : ((1 : T.Stretch).toFun x).PosDef := Matrix.PosDef.one
  refine ⟨fun l => .line 1 G h1 hG (ψ l), (MetricFrame.isSmoothFamily_const 1).line
    (MetricFrame.isSmoothFamily_const G) (fun _ => h1) (fun _ => hG)
      (Real.smoothTransition.contDiff.comp (by fun_prop)) fun l => (ψ l).2, fun l x => ?_,
    fun l x hx => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · exact convex_posDef n (h1 x) (hG x) (sub_nonneg.2 (ψ l).2.2) (ψ l).2.1 (sub_add_cancel 1 _)
  · show (1 - (ψ l : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (ψ l : ℝ) • G.toFun x = 1
    rw [hx, ← add_smul, sub_add_cancel, one_smul]
  · have h2 : (ψ l : ℝ) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    exact MetricFrame.Stretch.ext (funext fun x => by simp [h2])
  · have h2 : (ψ l : ℝ) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    exact MetricFrame.Stretch.ext (funext fun x => by simp [h2])

/-- **Terms on the slices of the ends** which begin late are late terms. -/
theorem QuaternionBundle.Ends.one_mem_lateData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F.Ends N ε} {R : ℝ} {z : T.Stretch × ((M → FormSpace) → M → FormSpace)}
    (h : z ∈ W.slicedData R) (h0 : ∀ A x, W.time x < R → z.2 A x = 0) :
    (1, z.2) ∈ W.lateData R := by
  obtain ⟨r, r', hr, hrr', hr', η, Ω, t, N', J', h1, h2⟩ := h
  refine ⟨fun _ _ => rfl, h0, fun _ hx => h0 _ _ hx, fun k A B x hA hB hx hAB => ?_⟩
  rcases lt_or_ge (W.time x) R with hx' | hx'
  · rw [h0 A x hx', h0 B x hx']
  obtain ⟨j, c, h3, h4⟩ := h1.exists_eq k
  have hj : x ∈ N' j := h3.superset ⟨hx, hrr'.trans_le (hr'.trans hx')⟩
  exact h2.eq_of_slice j hA hB hj fun y hy hyx => hAB y (h3.subset hy).1
    (add_right_cancel ((h4 y hy).symm.trans (hyx.trans (h4 x hj))))

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ} {X X' : Bordism N N'}
  {j : OpenPartialHomeomorph X.Space X'.Space} {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The numbers of solutions on paths from a late datum to its images** agree on two isomorphic
bordisms, up to a common sign.  The data contain given late perturbations. -/
theorem IsIsomorphism.exists_isPathNumber [Finite ι] [Finite κ] (h : X.IsIsomorphism X' j U)
    (m : X.Model) (m' : X'.Model) {α : Type*} [Finite α] {i : α → Equiv.Perm X.Space}
    {V : α → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : α → Set X.Space}
    (hs : ∀ a, m.bundle.IsSymmetry (fun _ : ℝ => i a) (fun _ => V a) (C a))
    {i' : α → Equiv.Perm X'.Space} {V' : α → X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C' : α → Set X'.Space}
    (hs' : ∀ a, m'.bundle.IsSymmetry (fun _ : ℝ => i' a) (fun _ => V' a) (C' a))
    (hC' : ∀ a, IsCompact (C' a)) (hi : ∀ a x, j (i a x) = i' a (j x)) :
    ∃ ρ, ∀ {R}, ρ < R → ∀ {Q : Perturbation m.bundle} {Q' : Perturbation m'.bundle},
      m.ends.IsLateTerm Q R → m'.ends.IsLateTerm Q' R →
        ∃ (p : Family m.bundle Unit) (p' : Family m'.bundle Unit),
          p.IsRegularIn m.ends Q (m.ends.slicedData R) 0 ∧
          p'.IsRegularIn m'.ends Q' (m'.ends.slicedData R) 0 ∧
          (∀ x, ρ < m.ends.time x → (p.metric ()).toFun x = 1) ∧ p'.metric () = 1 ∧
          (1, p.term ()) ∈ m.ends.lateData R ∧ (1, p'.term ()) ∈ m'.ends.lateData R ∧
          ∀ (σ : SignSystem m.ends Q o₀ r r') (σ' : SignSystem m'.ends Q' o₀ r r'),
            ∃ e : ℤˣ, ∀ (a : α) (q : Family m.bundle Unit) (q' : Family m'.bundle Unit),
              (q.metric (), q.term ()) = (hs a).image (p.metric (), p.term ()) →
              (q'.metric (), q'.term ()) = (hs' a).image (p'.metric (), p'.term ()) →
                ∃ n, IsPathNumber σ' (m'.ends.slicedData R) p' q' n ∧
                  IsPathNumber σ (m.ends.slicedData R) p q ((e : ℤ) • n) := by
  obtain ⟨ρ₀, hρ₀, hj, hE⟩ := h.exists_isEquivalence m m'
  obtain ⟨ρ, h1, h2⟩ : ∃ ρ, ρ₀ ≤ ρ ∧ ∀ a, ∀ x ∈ C' a, m'.ends.time x ≤ ρ := by
    choose b hb using fun a =>
      ((hC' a).image m'.ends.isEndSystem.contMDiff.continuous).bddAbove
    obtain ⟨ρ, hρ⟩ := (finite_range b).bddAbove
    exact ⟨max ρ₀ ρ, le_max_left _ _, fun a x hx => (hb a ⟨x, hx, rfl⟩).trans
      ((hρ ⟨a, rfl⟩).trans (le_max_right _ _))⟩
  refine ⟨ρ + 1, fun {R} hR {Q Q'} hQ hQ' => ?_⟩
  -- the metrics on the second bordism
  let G (a : α) : m'.frame.Stretch :=
    (1 : m'.frame.Stretch).comap ((hs' a).contMDiff_apply 0) ((hs' a).det_derivMatrix_pos 0)
  have hG (a : α) {x : X'.Space} (hx : ρ < m'.ends.time x) : (G a).toFun x = 1 := by
    refine (((hs' a).isEquivalence 0 (hC' a)).comap_toFun 1 fun h => (h2 a x h).not_gt hx).trans ?_
    show CFC.sqrt ((1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * 1) = 1
    simp
  choose g hg hgp hg1 hg0 hgG using fun a => exists_metricPath (G := G a)
    ((1 : m'.frame.Stretch).posDef_comap _ _)
  obtain ⟨τ', P', hP'⟩ := m'.ends.exists_forall_isRegularIn (fun _ => m'.exists_time_pos)
    (fun e => (Sum.elim N N' e).isRegular) (fun e => (Sum.elim N N' e).exists_detects)
    (hρ₀.trans h1) ((lt_add_one ρ).trans hR) hQ' (α := Option α)
    (G := fun o => o.elim (fun _ => 1) g)
    (Option.rec (MetricFrame.isSmoothFamily_const 1) hg)
    (Option.rec (fun _ _ => Matrix.PosDef.one) hgp)
    (Option.rec (fun _ _ _ => rfl) fun a l x hx => hg1 a l x (hG a hx))
  have hP1 (o : Option α) (l : Unit × ℝ) (x) (hx : ρ + 1 < m'.ends.time x) :
      ((P' o).metric l).toFun x = 1 := by
    rw [(hP' o).1]
    rcases o with _ | a
    · rfl
    · exact hg1 a l x (hG a ((lt_add_one ρ).trans hx))
  let p' : Family m'.bundle Unit := (P' none).comp (f := fun _ => ((), 0)) contDiff_const
  have hm' : p'.metric () = 1 := congrFun (hP' none).1 _
  have hτ' : p'.term () = τ' := (hP' none).2.1 _
  have hp' : p'.IsRegularIn m'.ends Q' (m'.ends.slicedData R) 0 := by
    refine ⟨(hP' none).2.2.2.2.toIsIn.comp _, fun x => ?_⟩
    rintro ⟨⟨⟩, A⟩ hz
    have h3 : ((P' none).problem fun _ _ => ()).AgreesNear
        ((p'.problem fun _ _ => ()).comp Prod.fst) ((), 0) := .of_forall fun l =>
      ⟨(congrFun (hP' none).1 l).trans hm'.symm, ((hP' none).2.1 l).trans hτ'.symm, rfl⟩
    exact h3.isRegularTo_iff (k := 0) |>.1 (((hP' none).2.2.2.2.isRegularTo x).mono
      (singleton_subset_iff.2 hz.2)) _ ⟨hz.1, rfl⟩
  have hpw : p'.IsWithin {x | R ≤ m'.ends.time x} :=
    ⟨(hP' none).2.2.1.fixedTerm, (hP' none).2.2.1.localTerm⟩
  have hps : p'.IsSliced m'.ends (ρ + 1) := by
    obtain ⟨b, b', h3, h4, h5, h6⟩ := (hP' none).2.2.2.1 _ (lt_add_one ρ)
    exact ⟨b, b', h3, h4, h5, fun _ => h6 _⟩
  -- the perturbation on the first bordism
  obtain ⟨τ, hτ, hc⟩ := hE.exists_carriedTerm (r := ρ + 1)
    (fun k t y ht => hj k t y ((h1.trans_lt (lt_add_one ρ)).trans ht))
    (fun x hx => hx.trans (h1.trans (lt_add_one ρ).le)) (by linarith) hR hQ
    hp'.toIsCylindrical hpw fun x hx => hP1 none _ x hx
  obtain ⟨p, hp, hpm, hpt, hpI⟩ := hc hp'.toIsCylindrical hpw (fun _ => hP1 none _) (fun _ => rfl)
    hps
  choose P hP hPm hPt hPI using fun o => hc (hP' o).2.2.2.2.toIsCylindrical (hP' o).2.2.1 (hP1 o)
    (fun l => ((hP' o).2.1 l).trans hτ'.symm) ((hP' o).2.2.2.1 _ (lt_add_one ρ))
  refine ⟨p, p', ⟨hp, fun x => ?_⟩, hp', fun x hx => ?_, hm', QuaternionBundle.Ends.one_mem_lateData
    (hp.mem ()) fun A x hx => (hpt () ▸ hτ).eq_zero A hx, QuaternionBundle.Ends.one_mem_lateData
      (hp'.mem ()) fun A x hx => hpw.term_eq_zero hx.not_ge () A, fun σ σ' => ?_⟩
  · exact (hpI.isRegularTo_iff p'.continuous_metric p.continuous_metric hj).2 (hp'.isRegularTo x)
  · refine (congrArg (fun G => G.toFun x) (hpm ())).trans ((hE.comap_toFun _ fun h =>
      ((h1.trans_lt (lt_add_one ρ)).trans hx).not_ge h).trans ?_)
    rw [hm']
    show CFC.sqrt ((1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * 1) = 1
    simp
  obtain ⟨e, he⟩ := hpI.exists_number_eq_mul hj σ' σ hp'.toIsOver hp.toIsOver
    fun e => (Sum.elim N N' e).isRegular
  -- the paths
  have h3 (a : α) {t : ℝ} (ht : t ≤ -1) : ∀ᶠ l in 𝓝 ((), t), (P' (some a)).AgreesAt l p' () := by
    filter_upwards [continuous_snd.continuousAt.eventually_lt_const (show t < 0 by linarith)]
      with l hl
    exact ⟨((congrFun (hP' (some a)).1 l).trans (hg0 a l hl.le)).trans hm'.symm,
      ((hP' (some a)).2.1 l).trans hτ'.symm⟩
  have h4 (a : α) {t : ℝ} (ht : 1 ≤ t) : ∀ᶠ l in 𝓝 ((), t), (P' (some a)).metric l = G a := by
    filter_upwards [continuous_snd.continuousAt.eventually_const_lt (show 1 / 2 < t by linarith)]
      with l hl
    exact (congrFun (hP' (some a)).1 l).trans (hgG a l hl.le)
  have h5 (a : α) {l : Unit × ℝ} (hl : (P' (some a)).AgreesAt l p' ()) :
      (P (some a)).AgreesAt l p () :=
    ⟨by rw [hPm, hpm, hl.1], (hPt _ l).trans (hpt ()).symm⟩
  refine ⟨e, fun a q q' hq hq' => ⟨_, ⟨P' (some a), (hP' (some a)).2.2.2.2, fun t => h3 a,
    fun t ht => ?_, rfl⟩, P (some a), ⟨hP (some a), fun x => ?_⟩, fun t ht => (h3 a ht).mono
      fun l => h5 a, fun t ht => ?_, ?_⟩⟩
  · have h6 : q'.metric () = G a := (congrArg Prod.fst hq').trans (by
      show (p'.metric ()).comap ((hs' a).contMDiff_apply 0) ((hs' a).det_derivMatrix_pos 0) = _
      rw [hm'])
    exact (h4 a ht).mono fun l hl => ⟨hl.trans h6.symm, ((hP' (some a)).2.1 l).trans
      (hτ'.symm.trans (congrArg Prod.snd hq').symm)⟩
  · exact ((hPI _).isRegularTo_iff (P' (some a)).continuous_metric (P (some a)).continuous_metric
      hj).2 ((hP' (some a)).2.2.2.2.isRegularTo x)
  · refine (h4 a ht).mono fun l hl => ⟨?_, (hPt _ l).trans ((hpt ()).symm.trans
      (congrArg Prod.snd hq).symm)⟩
    refine Eq.trans ?_ (congrArg Prod.fst hq).symm
    show _ = (p.metric ()).comap ((hs a).contMDiff_apply 0) ((hs a).det_derivMatrix_pos 0)
    rw [hPm, hpm, hl, hm']
    exact MetricFrame.comap_comap_eq _ _ _ _ _ _ _ _ _ (funext fun x => (hi a x).symm)
  · have h6 := (h3 a le_rfl).self_of_nhds
    funext x y
    rw [he (hP' (some a)).2.2.2.2.toIsOver (hP (some a)).toIsOver (hPI _) h6 (h5 a h6)]
    simp

end Bordism

end FurtherProofs.InstantonKnot
