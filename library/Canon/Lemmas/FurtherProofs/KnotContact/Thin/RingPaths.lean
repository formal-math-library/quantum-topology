/-
Paths of thin knots on one strand.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DirectRound
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Rings
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StrandPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TameFamilies

/-!
# Paths of thin knots on one strand

The strands around the circle with a bound are a convex set, so any two thin knots on one strand are
the ends of a path of such knots.  Along it the coefficients of direct words do not change.

## Main result

* `KnotContact.Thin.IsRing.eventually_associated`
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

/-- **Any two thin knots on one strand have the same coefficients of direct words**, up to units. -/
theorem IsRing.eventually_associated {C a : ℝ} (ha : 1 + 2 * C ≤ a) : ∀ᶠ m : ℕ in atTop,
    ∀ {f g f' g' : ℝ → ℝ}, IsRing C f g → IsRing C f' g' → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {K K' : SpaceKnot} {N : SlicedChord 1 m → ReebChord K}
        {N' : SlicedChord 1 m → ReebChord K'},
      IsRingKnot m a ε f g N → IsRingKnot m a ε f' g' N' →
      ∀ {J J' : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto 3 J modelStructure →
        StructureTendsto 3 J' modelStructure →
      ∀ {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
        {d' : ℕ → ReebChord K' → FreeAlgebra Coefficient (ReebChord K')},
      (∀ n, IsFramedDifferential K (J n) (d n)) → (∀ n, IsFramedDifferential K' (J' n) (d' n)) →
      ∀ᶠ n in atTop, ∀ (x : SlicedChord 1 m) (w : List (SlicedChord 1 m)), w.length ≤ 1 →
        (w = [] → x.degree = 1) →
        Associated (wordCoeff (w.map N) (d n (N x))) (wordCoeff (w.map N') (d' n (N' x))) := by
  filter_upwards [eventually_isSliced_of_isRing ha, eventually_gt_atTop 0] with m hsl hm f g f' g'
    h h'
  have hρ (i j : Fin 1) : (1 : Equiv.Perm (Fin 1)).SameCycle i j := Subsingleton.elim i j ▸ .rfl
  -- the strands of the path
  let path (b : ℝ) (f f' : ℝ → ℝ) (i : Fin 1) (x : ℝ × ℝ) : ℝ :=
    ripple m a b (fun _ θ => (1 - x.1) * f θ + x.1 * f' θ) i x.2
  have hpath (b : ℝ) {f f' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (i : Fin 1) :
      ContDiff ℝ ∞ (path b f f' i) := by
    simp only [path, ripple]
    fun_prop
  have hpath₀ (b : ℝ) (f f' : ℝ → ℝ) :
      (fun i θ => path b f f' i (0, θ)) = ripple m a b fun _ => f := by simp [path]
  have hpath₁ (b : ℝ) (f f' : ℝ → ℝ) :
      (fun i θ => path b f f' i (1, θ)) = ripple m a b fun _ => f' := by simp [path]
  have hr := hpath (a ^ 2) h.contDiff_f h'.contDiff_f
  have hz := hpath 0 h.contDiff_g h'.contDiff_g
  obtain ⟨C', -, hC⟩ := exists_forall_isTame (T := Icc 0 1) (ρ := 1) hm isCompact_Icc hr hz
    fun t ht => hsl (h.segment h' ht)
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_exists_chords (n := 1) hm C',
    IsSteep.eventually_exists_isNaming (n := 1) hm C', IsTame.eventually_isDirect hm C'] with ε
      (hε : 0 < ε) hchords hnames hdirect K K' N N' hN hN' J J' hJ hJ' d d' hd hd'
  have hK {K : SpaceKnot} {r z : Fin 1 → ℝ → ℝ} (h : IsKnot r z ε K) (t : ℝ) :
      K 0 t = point r z ε 0 ((1 : ℕ) * t) := by
    obtain ⟨i, hi⟩ := h
    rw [hi, Subsingleton.elim i 0]
  have key (x : SlicedChord 1 m) (w : List (SlicedChord 1 m)) (hw : w.length ≤ 1)
      (hx : w = [] → x.degree = 1) : ∀ᶠ n in atTop,
        Associated (wordCoeff (w.map N) (d n (N x))) (wordCoeff (w.map N') (d' n (N' x))) := by
    refine eventually_associated_wordCoeff_of_strands hr hz hε hρ
      (fun t ht => (hC t ht).toIsConfLoop) (i₀ := 0) isAdmissible_modelStructure (σ := fun _ => 1)
      hw (fun t ht K hK => ?_) (hK (by rw [hpath₀, hpath₀]; exact hN.isKnot))
      (hK (by rw [hpath₁, hpath₁]; exact hN'.isKnot))
      (by rw [hpath₀, hpath₀]; exact hN.isNaming) (by rw [hpath₁, hpath₁]; exact hN'.isNaming)
      hJ hJ' hd hd'
    obtain ⟨M, hM⟩ := hnames (hC t ht).toIsSteep hρ (fun _ => 1) K hK
    exact ⟨(hchords (hC t ht) hρ K hK).1, M, hM, hdirect (hC t ht) K hK _ _ (by simpa using hw)
      fun h => (hM.degree x).trans (hx (List.map_eq_nil_iff.1 h))⟩
  have := (hd 0).1.transverse.1.hasMorseChords.finite_reebChord
  have : Finite (SlicedChord 1 m) := .of_injective N hN.isNaming.bijective.1
  filter_upwards [eventually_all.2 fun x => eventually_imp_distrib_left.2 fun hx : x.degree = 1 =>
      key x [] (Nat.zero_le 1) fun _ => hx, eventually_all.2 fun x => eventually_all.2 fun y =>
        key x [y] le_rfl (by simp)] with n h1 h2 x w hw hx
  obtain _ | ⟨y, _ | ⟨y', w⟩⟩ := w
  · exact h1 x (hx rfl)
  · exact h2 x y
  · simp at hw

end KnotContact.Thin

end
