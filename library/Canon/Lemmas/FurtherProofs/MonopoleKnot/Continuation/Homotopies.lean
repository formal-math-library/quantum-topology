/-
Homotopies of continuation maps of monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ChainMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PathEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.ExistsRegular
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Homotopies of continuation maps

The equations of two continuation maps are joined by a path.  The monopoles on the path are the
matrix of a chain homotopy.  So an entry of the homotopy can be different from zero only if at some
point of the path there is a monopole of dimension minus one.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.hasDimension_of_agreesAt`: the dimension for a
  fixed parameter.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_map_sub_eq_of_isRegularTo`: regular
  paths.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_map_sub_eq`: the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module Function
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

/-- Finitely many parameters may be fixed. -/
private theorem isFredholm_comp_inr {X Y Λ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {L : Λ × X →L[ℝ] Y} (h : L.IsFredholm) :
    (L ∘L .inr ℝ Λ X).IsFredholm := by
  obtain ⟨v, hv⟩ := h.exists_isQuasiInverse
  refine .of_isQuasiInverse (v := .snd ℝ Λ X ∘L v) (LinearMap.IsQuasiInverse.comp
    (u := LinearMap.inr ℝ Λ X) (u' := LinearMap.snd ℝ Λ X) ⟨?_, ?_⟩ hv)
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
    have h0 : LinearMap.snd ℝ Λ X ∘ₗ LinearMap.inr ℝ Λ X - .id = 0 := sub_eq_zero.2 rfl
    rw [h0]
    exact .zero
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
    have h0 := (LinearMap.HasFiniteRange.of_finite_dom (f := -LinearMap.inl ℝ Λ X)).comp_right
      (LinearMap.fst ℝ Λ X)
    refine (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x => ?_)).mpr h0
    ext <;> simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- **The dimension for a fixed parameter.** -/
theorem Family.hasDimension_of_agreesAt [FiniteDimensional ℝ Λ] {P : S.Family Λ} {l : Λ}
    {Q : S.Family Unit} (h : Q.AgreesAt () P l) {v : M → PairSpace} {d : ℤ}
    (hd : (P.problem fun _ _ => ()).HasDimension (l, v) d) :
    (Q.problem fun _ _ => ()).HasDimension ((), v) (d - finrank ℝ Λ) := by
  obtain ⟨L, hL, hF, rfl⟩ := hd
  have h1 := isFredholm_comp_inr hF
  obtain ⟨-, h2⟩ := PropertyP.isFredholm_of_comp_inr h1
  have h3 : ((L ∘L .inr ℝ Λ _) ∘L .snd ℝ Unit S.theory.bundle.jets) ∘L .inr ℝ Unit _ =
    L ∘L .inr ℝ Λ _ := rfl
  obtain ⟨h4, h5⟩ := PropertyP.isFredholm_of_comp_inr
    (L := (L ∘L .inr ℝ Λ _) ∘L .snd ℝ Unit S.theory.bundle.jets) (h3 ▸ h1)
  refine ⟨_, ?_, h4, ?_⟩
  · intro l' J w hJ
    obtain ⟨h6, -⟩ := hL 0 J w hJ
    refine ⟨h6.mono fun x hx => hx.congr_of_eventuallyEq (.of_forall fun s => ?_),
      hasDerivAt_const _ _⟩
    have h7 : l + s • (0 : Λ) = l := by rw [smul_zero, add_zero]
    show S.theory.equation (Q.metric ()) (v + s • fun x => S.theory.inclusion (w x)) x +
      Q.term () (v + s • fun x => S.theory.inclusion (w x)) x +
        S.theory.fixing (Q.metric ()) v (s • fun x => S.theory.inclusion (w x)) x =
      S.theory.equation (P.metric (l + s • 0)) (v + s • fun x => S.theory.inclusion (w x)) x +
        P.term (l + s • 0) (v + s • fun x => S.theory.inclusion (w x)) x +
          S.theory.fixing (P.metric l) v (s • fun x => S.theory.inclusion (w x)) x
    rw [h7, h.1, h.2]
  · rw [h5, h3, h2, finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, add_zero,
      add_sub_cancel_right]

namespace Continuation

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {N N' : CountedDatum}
  {W : S.Continuation N N'}

private theorem map_single {P : S.Family Unit} (hP : P.IsCylindrical W) (a : N.CriticalClass)
    (b : N'.CriticalClass) : W.map hP (.single a 1) b = (P.problem fun _ _ => ()).number
      {z | z.2 ∈ withLimits W.toEnd (limits a b)} (W.signs.signs hP (limits a b)).sgn := by
  have := N'.isRegular.finite_criticalClass
  refine (mapOfMatrix_single_apply _ _ _ _).trans ((one_mul _).trans ?_)
  exact congrArg ((P.problem fun _ _ => ()).number · _) (ext fun z => and_iff_left (mem_univ z.1))

/-- An entry which is not zero comes from a monopole of dimension zero. -/
theorem exists_isSolution_of_entries_ne_zero {Λ : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : S.Family Λ} {hP : P.IsCylindrical W} {U : Set Λ}
    {a : N.CriticalClass} {b : N'.CriticalClass} (h : W.entries hP U a b ≠ 0) :
    ∃ l, ∃ v ∈ withLimits W.toEnd (limits a b), (P.problem fun _ _ => ()).IsSolution (l, v) ∧
      (P.problem fun _ _ => ()).HasDimension (l, v) 0 := by
  classical
  obtain ⟨q, hq⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
  exact ⟨_, _, q.out.2.2.1, q.out.2.1, (of_not_not fun h => hq (if_neg h) :
    (P.problem fun _ _ => ()).IsRegular q.out.1).hasDimension⟩

/-- **The monopoles on a regular path** are the entries of a homotopy. -/
theorem exists_map_sub_eq_of_isRegularTo (hE : finrank ℝ E = 4) {R : S.Family (Unit × ℝ)}
    (hR : R.HasRegularEnds W fun _ _ => ()) {Q Q' : S.Family Unit} (hQ : Q.IsCylindrical W)
    (hQ' : Q'.IsCylindrical W) (h0 : ∀ᶠ m in 𝓝 ((), -1), R.AgreesAt m Q ())
    (h1 : ∀ᶠ m in 𝓝 ((), 1), R.AgreesAt m Q' ())
    (hr : ∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 1) :
    ∃ h : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
      W.map hQ' - W.map hQ = h ∘ₗ N.differential + N'.differential ∘ₗ h ∧
        ∀ a b, h (.single a 1) b ≠ 0 → ∃ m, ∃ v ∈ withLimits W.toEnd (limits a b),
          (R.problem fun _ _ => ()).IsSolution (m, v) ∧
            (R.problem fun _ _ => ()).HasDimension (m, v) 0 := by
  have := N'.isRegular.finite_criticalClass
  have hC : S.theory.IsCondition fun (_ : Unit) (_ : M → PairSpace) => () :=
    S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  let B (i : ℤˣ) : S.Family Unit := if i = 1 then Q' else Q
  have hB (i : ℤˣ) : (B i).IsCylindrical W := by
    simp only [B]
    split_ifs <;> assumption
  have hRB (i : ℤˣ) (u : Unit) : ∀ᶠ m in 𝓝 (u, ((i : ℤ) : ℝ)), R.AgreesAt m (B i) m.1 := by
    obtain rfl | rfl := Int.units_eq_one_or i
    · simpa [B] using h1
    · simpa [B] using h0
  have hRB' (i : ℤˣ) (u : Unit) := (hRB i u).mono fun m hm =>
    (⟨hm.1, hm.2, rfl⟩ : _ ∧ _ ∧ (fun _ : M → PairSpace => ()) = fun _ => ())
  have hfc : IsCompact {l : Unit × ℝ | (0 : ℝ) + l.2 ^ 2 ≤ 2} := by
    refine (isCompact_univ.prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun l hl => ⟨trivial, abs_le.1
        (abs_le_of_sq_le_sq ?_ zero_le_two)⟩
    have h1 : 0 + l.2 ^ 2 ≤ 2 := hl
    linarith
  have hU := Family.isRegularOver_path hR hRB' hr (f := fun _ => 0) contDiff_const hfc
    (fun _ _ _ _ _ _ => .rfl) (c := fun _ _ _ => ())
  obtain ⟨t, -, h2⟩ := Family.exists_number_sub_eq hR hRB' hr (f := fun _ => 0) contDiff_const hfc
    (fun _ _ _ _ _ _ => .rfl) (c := fun _ _ _ => ()) (o := W.signs.signs hR.toIsCylindrical)
    (o' := fun i => W.signs.signs (hB i)) hE (W.signs.isCoherent _).isInvariant
    (fun i => (W.signs.isCoherent _).isInvariant) (fun _ => hC) fun i x u _ hv hv' _ _ L =>
      W.signs.sign_eq _ _ (hRB i u).self_of_nhds x hv hv' L
  refine ⟨(t * productSign Unit ℝ) • mapOfMatrix (W.entries hR.toIsCylindrical
    {l | 0 + l.2 ^ 2 < 1}), Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.ext fun b => ?_),
      fun a b hab => exists_isSolution_of_entries_ne_zero fun h => hab <| (congrArg (_ • ·)
        ((mapOfMatrix_single_apply _ _ _ _).trans ((one_mul _).trans h))).trans (smul_zero _)⟩
  have h3 : W.map hQ' (.single a 1) b - W.map hQ (.single a 1) b = _ :=
    (congrArg₂ (· - ·) (map_single hQ' a b) (map_single hQ a b)).trans
      (h2 (limits a b) fun k => hasLoss a b hE hU k)
  have h4 : -(-1 : ℤ) ^ finrank ℝ (Unit × ℝ) = 1 := by
    simp [finrank_zero_of_subsingleton (M := Unit)]
  have h5 : (-1 : ℤ) ^ finrank ℝ Unit = 1 := by simp [finrank_zero_of_subsingleton (M := Unit)]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, h4,
    h5, one_mul, one_mul, ← mul_add, ← mul_assoc] at h3
  refine h3.trans ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add]
  rfl

/-- **Homotopies**: two regular equations on a path have homotopic continuation maps.  Each entry of
the homotopy comes from a monopole of dimension minus one at a point of the path, after a change of
the equation by a self-dual form in `A`.  With such forms the solutions keep the allowed pairs. -/
theorem exists_map_sub_eq (hE : finrank ℝ E = 4)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x) {P : S.Family Λ}
    (hP : P.HasNecks W) {K : Set M} (hK : IsCompact K)
    (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
    (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
    {Q Q' : S.Family Unit} (hQ : Q.IsCylindrical W) (hQ' : Q'.IsCylindrical W) {l l' : Λ}
    (h0 : P.AgreesAt l Q ()) (h1 : P.AgreesAt l' Q' ())
    (hr : ∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0)
    (hr' : ∀ x, (Q'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0)
    {A : Set (M → PairSpace)}
    (hA : ∀ η, S.IsForm η → tsupport η ⊆ K → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A)
    (hAP : ∀ z ∈ segment ℝ l l', ∀ η ∈ A, ∀ hη : S.IsForm η, tsupport η ⊆ K →
      ((P.comp (f := fun _ : Unit => z) contDiff_const).addForm (b := fun _ => 1)
        contDiff_const hη).KeepsAllowed W) :
    ∃ h : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
      W.map hQ' - W.map hQ = h ∘ₗ N.differential + N'.differential ∘ₗ h ∧
        ∀ a b, h (.single a 1) b ≠ 0 → ∃ z ∈ segment ℝ l l', ∃ η ∈ A, ∃ hη : S.IsForm η,
          tsupport η ⊆ K ∧ ∃ v ∈ withLimits W.toEnd (limits a b),
            let R := ((P.comp (f := fun _ : Unit => z) contDiff_const).addForm (b := fun _ => 1)
              contDiff_const hη).problem fun _ _ => ()
            R.IsSolution ((), v) ∧ R.HasDimension ((), v) (-1) := by
  by_contra hG
  obtain ⟨g, hg, c, hc, η, hη, hgl, hηK, hηA, h2, h3, h4⟩ :=
    Family.HasNecks.exists_regular_path isRegular_slices hM hP hK hKP hKU h0 h1 hr hr' hA
  have h8 (m) : S.IsForm (c m • η) := ⟨hη.isSmooth.const_smul _, hη.hasCompactSupport.smul_left,
    fun x => ⟨by simp [(hη.eq_zero x).1], by simp [(hη.eq_zero x).2]⟩⟩
  have h9 (m) : ((P.comp (f := fun _ : Unit => g m) contDiff_const).addForm (b := fun _ => 1)
      contDiff_const (h8 m)).AgreesAt () ((P.comp hg).addForm hc hη) m :=
    ⟨rfl, funext₂ fun v x => by
      rw [Family.addForm_term, Family.addForm_term, one_smul]
      rfl⟩
  have h10 (m) : tsupport (c m • η) ⊆ K :=
    (closure_mono (support_const_smul_subset _ _)).trans hηK
  have h11 {m v} (hv : (((P.comp hg).addForm hc hη).problem fun _ _ => ()).IsSolution (m, v)) :
      (((P.comp (f := fun _ : Unit => g m) contDiff_const).addForm (b := fun _ => 1)
        contDiff_const (h8 m)).problem fun _ _ => ()).IsSolution ((), v) :=
    ⟨hv.isField, Eq.trans (funext fun x => congrArg₂ (fun q t => S.theory.equation q v x + t v x)
      (h9 m).1 (h9 m).2) hv.equation_eq_zero, rfl⟩
  have hR : ((P.comp hg).addForm hc hη).HasRegularEnds W fun _ _ => () :=
    { toIsCylindrical := ((hP.comp hg).addForm hc hη).toIsCylindrical
      isRegular := isRegular_slices
      keepsAllowed := fun m v x hv => hAP _ (hgl m) _ (hηA m) (h8 m) (h10 m) () v x (h11 hv)
      exists_lt_time := fun t U hU hne => W.isEndSystem.exists_lt_of_exists hU (hM U hU hne) t
      isCondition := S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const }
  obtain ⟨h, h5, h5'⟩ := exists_map_sub_eq_of_isRegularTo hE hR hQ hQ' h2 h3 h4
  refine hG ⟨h, h5, fun a b hab => ?_⟩
  obtain ⟨m, v, hv, h6, h7⟩ := h5' a b hab
  refine ⟨g m, hgl m, c m • η, hηA m, h8 m, h10 m, v, hv, h11 h6, ?_⟩
  have h12 := Family.hasDimension_of_agreesAt (h9 m) h7
  rwa [finrank_prod, finrank_zero_of_subsingleton, finrank_self] at h12

end Continuation

end FurtherProofs.MonopoleKnot.SpincBundle
