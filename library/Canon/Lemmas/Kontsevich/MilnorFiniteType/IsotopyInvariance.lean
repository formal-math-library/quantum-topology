/-
Milnor's invariants of a string link have at most one value, which does not change under isotopy.
-/
import Canon.Lemmas.FundamentalGroup.EventualValues
import Canon.Lemmas.GroupTheory.MagnusCast
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Approximation
import Canon.Lemmas.Kontsevich.MilnorFiniteType.LongitudeRecursion
import Canon.Lemmas.Kontsevich.MilnorFiniteType.MorseHom
import Canon.Lemmas.RingTheory.GradedCompletionFiltration
import Canon.Lemmas.Tangle.LongitudeLoop
import Canon.Lemmas.Tangle.ResolutionIsotopy
import Canon.Lemmas.Tangle.Tube.ParallelLemma
import Canon.Tangle.MilnorInvariant
import Canon.Tangle.Isotopy

/-!
# Uniqueness and isotopy invariance of Milnor's invariants

In the group of a string link the meridian of a string times its longitude is the longitude times
the meridian of the bottom face.  If a word is the longitude modulo a term of the lower central
series, this gives an equation in the group that holds, with its witnesses, in the group of every
Morse string link near the string link.  The holonomy homomorphisms of these turn it into a
congruence which determines the Magnus coefficients of the word.  So two words of one string
link, or of two nearby ones, have the same coefficients.

## Main results

* `TangleB.IsStringLink.IsMilnorInvariant.eq`: the value is unique.
* `TangleB.IsStringLink.IsMilnorInvariant.eq_of_fixedEndIsotopic`: isotopic string links have
  the same value, when every string link has one.
-/

open Set Filter GradedCompletion FreeAlgebra unitInterval
open scoped Topology commutatorElement

noncomputable section

/-- Values that multiply eventually are eventually, on the image of a word, those of the
homomorphism given by the values on the letters. -/
theorem FreeGroup.eventually_lift_eq {X G H Z : Type*} [Group G] [Group H] {l : Filter Z}
    {f : G → Z → H} (hm : ∀ g g', ∀ᶠ z in l, f (g * g') z = f g z * f g' z)
    (θ : FreeGroup X →* G) (u : FreeGroup X) :
    ∀ᶠ z in l, f (θ u) z = FreeGroup.lift (fun x => f (θ (FreeGroup.of x)) z) u := by
  have h1 : ∀ᶠ z in l, f 1 z = 1 := (hm 1 1).mono fun z h => by
    rw [mul_one] at h
    exact left_eq_mul.1 h
  induction u using FreeGroup.induction_on with
  | C1 => simpa only [_root_.map_one] using h1
  | of x => exact Eventually.of_forall fun z => (FreeGroup.lift_apply_of).symm
  | inv_of x _ =>
    filter_upwards [hm (θ (FreeGroup.of x)⁻¹) (θ (FreeGroup.of x)), h1] with z h h'
    rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one, h'] at h
    rw [(FreeGroup.lift fun y => f (θ (FreeGroup.of y)) z).map_inv, FreeGroup.lift_apply_of]
    exact eq_inv_of_mul_eq_one_left h.symm
  | mul a b ha hb =>
    filter_upwards [ha, hb, hm (θ a) (θ b)] with z h h' h''
    rw [_root_.map_mul, _root_.map_mul, h'', h, h']

/-- Series with constant term `1` that multiply eventually are, on the term of index `k` of the
lower central series, eventually `1` up to the degree `k`. -/
theorem GradedCompletion.eventually_sub_one_mem_degreeGE {G Z R X : Type*} [Group G] [CommRing R]
    {l : Filter Z} {f : G → Z → (GradedCompletion (gradedPart R X))ˣ}
    (h0 : ∀ g z, component (gradedPart R X) 0 (f g z : GradedCompletion (gradedPart R X)) = 1)
    (hm : ∀ g g', ∀ᶠ z in l, f (g * g') z = f g z * f g' z) {k : ℕ} {g : G}
    (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries k) :
    ∀ᶠ z in l, (f g z : GradedCompletion (gradedPart R X)) - 1 ∈
      degreeGE (gradedPart R X) (k + 1) := by
  set θ : FreeGroup G →* G := FreeGroup.lift id with hθ
  have hθs : Function.Surjective θ := fun x => ⟨FreeGroup.of x, FreeGroup.lift_apply_of⟩
  have hmap := Subgroup.map_lowerCentralSeries (S := (⊤ : Subgroup (FreeGroup G))) θ k
  rw [Subgroup.map_top_of_surjective θ hθs] at hmap
  rw [← hmap] at hg
  obtain ⟨u, hu, rfl⟩ := hg
  filter_upwards [FreeGroup.eventually_lift_eq hm θ u] with z hz
  rw [hz]
  exact sub_one_mem_degreeGE_of_mem_lowerCentralSeries (fun v => by
    induction v using FreeGroup.induction_on with
    | C1 => rw [_root_.map_one, Units.val_one, component_zero_one]
    | of x => rw [FreeGroup.lift_apply_of]; exact h0 _ _
    | inv_of x hx =>
      rw [_root_.map_inv]
      exact component_zero_of_mul_eq_one (Units.mul_inv _) hx
    | mul a b ha hb =>
      rw [_root_.map_mul, Units.val_mul, component_zero_mul, ha, hb, one_mul]) k hu

namespace TangleB

variable {n : ℕ} {p : Fin n → ℝ}

/-- The strings of a tangle as continuous curves on the unit interval. -/
def arcCurves (T : TangleB n 0) : Fin n → C(I, ℝ × ℝ × ℝ) :=
  fun i => ⟨fun t => T.arc i t, (T.arc_contDiff i).continuous.comp continuous_subtype_val⟩

/-- A compact part of the complement of a string link is in the complement of every string link
of the same height with nearby strings. -/
theorem IsStringLink.eventually_subset_complement {L : TangleB n 0} (hL : L.IsStringLink p)
    {C : Set (ℝ × ℝ × ℝ)} (hC : IsCompact C) (hCL : C ⊆ L.complement) :
    ∀ᶠ T in comap arcCurves (𝓝 L.arcCurves),
      T.IsStringLink p → T.height = L.height → C ⊆ T.complement := by
  have hU : IsOpen {a : Fin n → C(I, ℝ × ℝ × ℝ) | ∀ i, MapsTo (a i) univ Cᶜ} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    have h : IsOpen {g : C(I, ℝ × ℝ × ℝ) | MapsTo g univ Cᶜ} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hC.isClosed.isOpen_compl
    exact h.preimage (continuous_apply (A := fun _ : Fin n => C(I, ℝ × ℝ × ℝ)) i)
  have hmem : L.arcCurves ∈ {a : Fin n → C(I, ℝ × ℝ × ℝ) | ∀ i, MapsTo (a i) univ Cᶜ} :=
    fun i t _ ht => (hCL ht).2 (Or.inl (mem_iUnion.2 ⟨i, t, t.2, rfl⟩))
  filter_upwards [preimage_mem_comap (hU.mem_nhds hmem)] with T hT hTp hTh x hx
  refine ⟨?_, ?_⟩
  · have := (hCL hx).1
    rw [hL.1, ← hTh] at this
    rw [hTp.1]
    exact this
  · rintro (hm | hm)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hm
      exact hT i (mem_univ (⟨t, ht⟩ : I)) hx
    · obtain ⟨j, -⟩ := mem_iUnion.1 hm
      exact j.elim0

namespace IsStringLink

variable {L T : TangleB n 0}

/-- Straight paths in two sets between the same points have the same points. -/
theorem segPath_coe_eq {S S' : Set (ℝ × ℝ × ℝ)} {x y x' y' : ℝ × ℝ × ℝ}
    (h : ∀ t : I, segPoint x y t ∈ S) (h' : ∀ t : I, segPoint x' y' t ∈ S') (hx : x = x')
    (hy : y = y') (s : I) : (segPath x y h s : ℝ × ℝ × ℝ) = segPath x' y' h' s := by
  subst hx hy
  rfl

/-- Concatenations of paths with the same points have the same points. -/
theorem trans_coe_eq {S S' : Set (ℝ × ℝ × ℝ)} {a b c : S} {a' b' c' : S'} {γ : Path a b}
    {δ : Path b c} {γ' : Path a' b'} {δ' : Path b' c'}
    (h : ∀ t, (γ t : ℝ × ℝ × ℝ) = γ' t) (h' : ∀ t, (δ t : ℝ × ℝ × ℝ) = δ' t) (t : I) :
    (γ.trans δ t : ℝ × ℝ × ℝ) = γ'.trans δ' t := by
  simp only [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- String links over the same points of the same height have the same meridian loops. -/
theorem meridianLoop_coe_eq (hL : L.IsStringLink p) (hT : T.IsStringLink p)
    (hh : T.height = L.height) (i : Fin n) (t : I) :
    (hT.meridianLoop i t : ℝ × ℝ × ℝ) = hL.meridianLoop i t := by
  obtain ⟨_, _, _, _, _, e⟩ := hL.exists_meridianLoop_eq i
  obtain ⟨_, _, _, _, _, e'⟩ := hT.exists_meridianLoop_eq i
  rw [e, e']
  exact trans_coe_eq (segPath_coe_eq _ _ (by rw [hh, hL.1, hT.1]) (by rw [hh]))
    (trans_coe_eq (segPath_coe_eq _ _ (by rw [hh]) (by rw [hh]))
      (trans_coe_eq (segPath_coe_eq _ _ (by rw [hh]) (by rw [hh]))
        (trans_coe_eq (segPath_coe_eq _ _ (by rw [hh]) (by rw [hh]))
          (segPath_coe_eq _ _ (by rw [hh]) (by rw [hh, hL.1, hT.1]))))) t

/-- String links over the same points of the same height have the same meridian loops of the
bottom face. -/
theorem meridianLoopBottom_coe_eq (hL : L.IsStringLink p) (hT : T.IsStringLink p) (j : Fin n)
    (t : I) : (hT.meridianLoopBottom j t : ℝ × ℝ × ℝ) = hL.meridianLoopBottom j t := by
  obtain ⟨_, _, _, _, _, e⟩ := hL.exists_meridianLoopBottom_eq j
  obtain ⟨_, _, _, _, _, e'⟩ := hT.exists_meridianLoopBottom_eq j
  rw [e, e']
  exact trans_coe_eq (segPath_coe_eq _ _ (by rw [hT.1, hL.1]) rfl)
    (trans_coe_eq (segPath_coe_eq _ _ rfl rfl)
      (trans_coe_eq (segPath_coe_eq _ _ rfl rfl)
        (trans_coe_eq (segPath_coe_eq _ _ rfl rfl)
          (segPath_coe_eq _ _ rfl (by rw [hT.1, hL.1]))))) t

/-- String links over the same points of the same height have the same meridian loops of the
bottom face, carried up along the front edge. -/
theorem bottomLoop_coe_eq (hL : L.IsStringLink p) (hT : T.IsStringLink p)
    (hh : T.height = L.height) (j : Fin n) (t : I) :
    ((T.frontEdge.trans ((hT.meridianLoopBottom j).trans T.frontEdge.symm)) t : ℝ × ℝ × ℝ) =
      (L.frontEdge.trans ((hL.meridianLoopBottom j).trans L.frontEdge.symm)) t := by
  have hw : T.width = L.width := hT.1.trans hL.1.symm
  have hfe : ∀ s, (T.frontEdge s : ℝ × ℝ × ℝ) = L.frontEdge s := fun s => by
    change segPoint _ _ (s : ℝ) = segPoint _ _ (s : ℝ)
    rw [hw, hh]
  have hfe' : ∀ s, (T.frontEdge.symm s : ℝ × ℝ × ℝ) = L.frontEdge.symm s := fun s => hfe _
  exact trans_coe_eq hfe (trans_coe_eq (hL.meridianLoopBottom_coe_eq hT j) hfe') t

end IsStringLink

/-- The congruence that a word satisfies at a Morse string link with the holonomy homomorphism
`φ`: below the degree `r + 2` the series of the meridian times that of the word is that of the word
times that of the meridian of the bottom face. -/
def IsCongruentWord (top : Fin n → (GradedCompletion (gradedPart ℂ (Fin n)))ˣ) (j : Fin n)
    (r : ℕ) (T : TangleB n 0) (hT : T.IsStringLink p)
    (φ : (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ →*
      (GradedCompletion (gradedPart ℂ (Fin n)))ˣ) (w : FreeGroup (Fin n)) : Prop :=
  (FreeGroup.lift top (FreeGroup.of j) : GradedCompletion (gradedPart ℂ (Fin n))) *
      FreeGroup.lift top w -
    FreeGroup.lift top w * (φ (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk
        (T.frontEdge.trans ((hT.meridianLoopBottom j).trans T.frontEdge.symm))))) :
          GradedCompletion (gradedPart ℂ (Fin n))) ∈
    degreeGE (gradedPart ℂ (Fin n)) (r + 2)

/-- A longitude word of a string link satisfies the congruence at all Morse string links in
whose complements the compact parts of its complement eventually lie. -/
theorem IsStringLink.IsZeroFramedLongitudeWord.eventually_congruent {L : TangleB n 0}
    {hL : L.IsStringLink p} {k r : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (hw : hL.IsZeroFramedLongitudeWord k j w) (hr : r ≤ k)
    {top : Fin n → (GradedCompletion (gradedPart ℂ (Fin n)))ˣ} {Z : Type*} {l : Filter Z}
    {T : Z → TangleB n 0} (hT : ∀ z, (T z).IsStringLink p) (hh : ∀ z, (T z).height = L.height)
    (hY : ∀ C, IsCompact C → C ⊆ L.complement → ∀ᶠ z in l, C ⊆ (T z).complement)
    (φ : ∀ z, (FundamentalGroup ↥(T z).complement (T z).basePoint)ᵐᵒᵖ →*
      (GradedCompletion (gradedPart ℂ (Fin n)))ˣ)
    (h0 : ∀ z g, component (gradedPart ℂ (Fin n)) 0
      (φ z g : GradedCompletion (gradedPart ℂ (Fin n))) = 1)
    (htop : ∀ z i, φ z ((hT z).meridianHom (FreeGroup.of i)) = top i) :
    ∀ᶠ z in l, IsCongruentWord top j r (T z) (hT z) (φ z) w := by
  obtain ⟨-, d, c, hc, hmem⟩ := hw
  have ho : ∀ z, ((T z).basePoint : ℝ × ℝ × ℝ) = (L.basePoint : ℝ × ℝ × ℝ) := fun z => by
    simp [basePoint, hh z, hL.1, (hT z).1]
  obtain ⟨f, hf, hm, he⟩ := VanKampen.exists_eventual_values (o := L.basePoint) ho hY φ
  have hf0 : ∀ g z, component (gradedPart ℂ (Fin n)) 0
      (f g z : GradedCompletion (gradedPart ℂ (Fin n))) = 1 := fun g z => by
    obtain ⟨x, hx⟩ := hf g z
    rw [← hx]
    exact h0 z x
  set β := MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (L.frontEdge.trans ((hL.meridianLoopBottom j).trans L.frontEdge.symm)))) with hβ
  have hrel := hL.meridianHom_of_mul_longitude hc
  set lam := MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc)))
  rw [← hβ] at hrel
  set ζ := (hL.meridianHom w)⁻¹ * lam with hζ
  have hlam : lam = hL.meridianHom w * ζ := by rw [hζ, mul_inv_cancel_left]
  have hx : ⁅ζ, β⁆ ∈ (⊤ : Subgroup (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ
      ).lowerCentralSeries (k + 1) := by
    rw [Subgroup.mem_lowerCentralSeries_succ_iff]
    exact Subgroup.subset_closure ⟨ζ, hmem, β, Subgroup.mem_top _, rfl⟩
  have heq : hL.meridianHom (FreeGroup.of j) * hL.meridianHom w =
      hL.meridianHom w * (⁅ζ, β⁆ * β) := by
    have h := hrel
    rw [hlam] at h
    rw [commutatorElement_def, eq_mul_inv_of_mul_eq ((mul_assoc _ _ _).trans h)]
    group
  have hgen : ∀ᶠ z in l, ∀ i, f (hL.meridianHom (FreeGroup.of i)) z = top i := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [he (hL.meridianLoop i)] with z hz
    rw [hL.meridianHom_of, hz ((hT z).meridianLoop i)
      (fun t => hL.meridianLoop_coe_eq (hT z) (hh z) i t), ← (hT z).meridianHom_of, htop z i]
  filter_upwards [hgen, FreeGroup.eventually_lift_eq hm hL.meridianHom w,
    FreeGroup.eventually_lift_eq hm hL.meridianHom (FreeGroup.of j * w),
    hm (hL.meridianHom w) (⁅ζ, β⁆ * β), hm ⁅ζ, β⁆ β,
    GradedCompletion.eventually_sub_one_mem_degreeGE hf0 hm hx,
    he (L.frontEdge.trans ((hL.meridianLoopBottom j).trans L.frontEdge.symm))]
    with z hg hW hjW h1 h2 hx' hb
  rw [funext hg] at hW hjW
  have hB := hb _ (fun t => hL.bottomLoop_coe_eq (hT z) (hh z) j t)
  rw [← hβ] at hB
  rw [map_mul hL.meridianHom, heq, h1, h2, hW, map_mul, hB] at hjW
  rw [IsCongruentWord, ← Units.val_mul, ← hjW, Units.val_mul, Units.val_mul, ← mul_sub,
    ← sub_one_mul]
  refine degreeGE_antitone (𝒜 := gradedPart ℂ (Fin n)) (by omega : r + 2 ≤ k + 1 + 1) ?_
  have hall : ∀ x : GradedCompletion (gradedPart ℂ (Fin n)),
      x ∈ degreeGE (gradedPart ℂ (Fin n)) 0 := fun x => by simp
  simpa using mul_mem_degreeGE (hall (FreeGroup.lift top w :
    (GradedCompletion (gradedPart ℂ (Fin n)))ˣ)) (mul_mem_degreeGE hx' (hall _))

/-- Two words that satisfy the congruence at one string link have the same Magnus coefficients. -/
theorem magnus_repr_eq_of_congruent {T : TangleB n 0} {hT : T.IsStringLink p}
    {top : Fin n → (GradedCompletion (gradedPart ℂ (Fin n)))ˣ}
    (htop : ∀ i, component (gradedPart ℂ (Fin n)) 0
        (top i : GradedCompletion (gradedPart ℂ (Fin n))) = 1 ∧
      component (gradedPart ℂ (Fin n)) 1
        (top i : GradedCompletion (gradedPart ℂ (Fin n))) = ι ℂ i)
    {φ : (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ →*
      (GradedCompletion (gradedPart ℂ (Fin n)))ˣ}
    (h0 : ∀ g, component (gradedPart ℂ (Fin n)) 0
      (φ g : GradedCompletion (gradedPart ℂ (Fin n))) = 1)
    {j : Fin n} (h1 : component (gradedPart ℂ (Fin n)) 1
      (φ (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (T.frontEdge.trans ((hT.meridianLoopBottom j).trans T.frontEdge.symm))))) :
          GradedCompletion (gradedPart ℂ (Fin n))) = ι ℂ j)
    {J : List (Fin n)} {w w' : FreeGroup (Fin n)}
    (hw : FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w = 1)
    (hw' : FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w' = 1)
    (hc : IsCongruentWord top j J.length T hT φ w)
    (hc' : IsCongruentWord top j J.length T hT φ w') :
    (basisFreeMonoid ℤ (Fin n)).repr (component (gradedPart ℤ (Fin n)) J.length
        (FreeGroup.magnus ℤ (Fin n) w : GradedCompletion (gradedPart ℤ (Fin n))))
        (FreeMonoid.ofList J) =
      (basisFreeMonoid ℤ (Fin n)).repr (component (gradedPart ℤ (Fin n)) J.length
        (FreeGroup.magnus ℤ (Fin n) w' : GradedCompletion (gradedPart ℤ (Fin n))))
        (FreeMonoid.ofList J) := by
  have h := mem_degreeGE.mp (FreeGroup.magnus_sub_mem_degreeGE_of_congruence
    (φ := FreeGroup.lift top) (fun i => by rw [FreeGroup.lift_apply_of]; exact (htop i).1)
    (fun i => by rw [FreeGroup.lift_apply_of]; exact (htop i).2) hw hw' (h0 _) h1
    (by rw [sub_self]; exact Submodule.zero_mem _) hc hc') J.length (Nat.lt_succ_self _)
  have e : FreeAlgebra.wordCoeffL ℂ (FreeMonoid.ofList J)
      ((FreeGroup.magnus ℂ (Fin n) w : GradedCompletion (gradedPart ℂ (Fin n))) -
        FreeGroup.magnus ℂ (Fin n) w') = 0 := by
    rw [FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList J) (d := J.length) rfl,
      h, map_zero, Finsupp.zero_apply]
  rw [map_sub, FreeGroup.wordCoeffL_magnus_intCast (R := ℂ) w,
    FreeGroup.wordCoeffL_magnus_intCast (R := ℂ) w', sub_eq_zero, Int.cast_inj] at e
  rwa [FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList J) (d := J.length) rfl,
    FreeAlgebra.wordCoeffL_apply_of_length (w := FreeMonoid.ofList J) (d := J.length) rfl] at e

/-- Two words that satisfy the congruence at the Morse string links near a string link have the
same Magnus coefficients, as such Morse string links exist. -/
theorem IsStringLink.magnus_repr_eq_of_eventually {L : TangleB n 0} (hL : L.IsStringLink p)
    {top : Fin n → (GradedCompletion (gradedPart ℂ (Fin n)))ˣ} {j : Fin n} {J : List (Fin n)}
    (htop : ∀ i, component (gradedPart ℂ (Fin n)) 0
        (top i : GradedCompletion (gradedPart ℂ (Fin n))) = 1 ∧
      component (gradedPart ℂ (Fin n)) 1
        (top i : GradedCompletion (gradedPart ℂ (Fin n))) = ι ℂ i)
    {w w' : FreeGroup (Fin n)}
    (hw : FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w = 1)
    (hw' : FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w' = 1)
    {h : ℝ} (hLh : L.height = h)
    (φ : ∀ z : {T : TangleB n 0 // T.IsStringLink p ∧ T.height = h ∧ T.IsMorse},
      (FundamentalGroup ↥z.1.complement z.1.basePoint)ᵐᵒᵖ →*
        (GradedCompletion (gradedPart ℂ (Fin n)))ˣ)
    (h0 : ∀ z g, component (gradedPart ℂ (Fin n)) 0
      (φ z g : GradedCompletion (gradedPart ℂ (Fin n))) = 1)
    (h1 : ∀ z, component (gradedPart ℂ (Fin n)) 1
      (φ z (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (z.1.frontEdge.trans ((z.2.1.meridianLoopBottom j).trans z.1.frontEdge.symm))))) :
          GradedCompletion (gradedPart ℂ (Fin n))) = ι ℂ j)
    (hc : ∀ᶠ z in comap (fun z => z.1.arcCurves) (𝓝 L.arcCurves),
      IsCongruentWord top j J.length z.1 z.2.1 (φ z) w ∧
        IsCongruentWord top j J.length z.1 z.2.1 (φ z) w') :
    (basisFreeMonoid ℤ (Fin n)).repr (component (gradedPart ℤ (Fin n)) J.length
        (FreeGroup.magnus ℤ (Fin n) w : GradedCompletion (gradedPart ℤ (Fin n))))
        (FreeMonoid.ofList J) =
      (basisFreeMonoid ℤ (Fin n)).repr (component (gradedPart ℤ (Fin n)) J.length
        (FreeGroup.magnus ℤ (Fin n) w' : GradedCompletion (gradedPart ℤ (Fin n))))
        (FreeMonoid.ofList J) := by
  obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.1 hc
  obtain ⟨T, hT, hTL⟩ := hL.exists_seq_isMorse
  have htend : Tendsto (fun k => (T k).arcCurves) atTop (𝓝 L.arcCurves) := by
    rw [tendsto_pi_nhds]
    intro i
    refine Metric.tendsto_nhds.2 fun η hη => (hTL η hη).mono fun k hk => ?_
    exact ContinuousMap.dist_lt_iff hη |>.2 fun t => (hk i t t.2).1
  obtain ⟨k, hk⟩ := (htend.eventually_mem hs).exists
  set z : {T : TangleB n 0 // T.IsStringLink p ∧ T.height = h ∧ T.IsMorse} :=
    ⟨T k, (hT k).1, (hT k).2.1.trans hLh, (hT k).2.2⟩
  exact magnus_repr_eq_of_congruent htop (h0 z) (h1 z) hw hw' (hsub (a := z) hk).1 (hsub hk).2

/-- The image of the unit interval under an increasing diffeomorphism of the line fixing its
ends is the unit interval. -/
theorem IsIncrDiffeo.image_Icc_eq {φ : ℝ → ℝ} (hφ : IsIncrDiffeo φ) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) : φ '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro - ⟨t, ht, rfl⟩
    have hmono := (strictMono_of_deriv_pos hφ.2.1).monotone
    exact ⟨h0.symm.le.trans (hmono ht.1), (hmono ht.2).trans h1.le⟩
  · have h := intermediate_value_Icc zero_le_one hφ.1.continuous.continuousOn
    rwa [h0, h1] at h

/-- A change of parametrisation of a tangle of intervals keeps its complement. -/
theorem IsReparam.complement_eq_of_intervals {T T' : TangleB n 0} (h : T.IsReparam T') :
    T.complement = T'.complement := by
  obtain ⟨e, τ, φ, ψ, hw, hh, harc, -⟩ := h
  have key : ∀ i, T'.arc (e i) '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := by
    intro i
    obtain ⟨hφ, h0, h1, he⟩ := harc i
    rw [image_congr he, ← image_image (T.arc i) (φ i), hφ.image_Icc_eq h0 h1]
  have hcar : T.carrier = T'.carrier := by
    simp only [carrier, iUnion_of_empty, union_empty]
    conv_rhs => rw [← e.surjective.iUnion_comp]
    exact iUnion_congr fun i => (key i).symm
  rw [complement, complement, hw, hh, hcar]

/-- The congruence holds at all Morse string links near a string link with the same complement. -/
theorem IsStringLink.IsZeroFramedLongitudeWord.eventually_congruent_near {L L' : TangleB n 0}
    {hL : L.IsStringLink p} {k r : ℕ} {j : Fin n} {w : FreeGroup (Fin n)}
    (hw : hL.IsZeroFramedLongitudeWord k j w) (hr : r ≤ k) (hL' : L'.IsStringLink p)
    {h : ℝ} (hLh : L.height = h) (hLh' : L'.height = h) (hC : L'.complement = L.complement)
    {top : Fin n → (GradedCompletion (gradedPart ℂ (Fin n)))ˣ}
    (φ : ∀ z : {T : TangleB n 0 // T.IsStringLink p ∧ T.height = h ∧ T.IsMorse},
      (FundamentalGroup ↥z.1.complement z.1.basePoint)ᵐᵒᵖ →*
        (GradedCompletion (gradedPart ℂ (Fin n)))ˣ)
    (h0 : ∀ z g, component (gradedPart ℂ (Fin n)) 0
      (φ z g : GradedCompletion (gradedPart ℂ (Fin n))) = 1)
    (htop : ∀ z i, φ z (z.2.1.meridianHom (FreeGroup.of i)) = top i) :
    ∀ᶠ z in comap (fun z => z.1.arcCurves) (𝓝 L'.arcCurves),
      IsCongruentWord top j r z.1 z.2.1 (φ z) w := by
  refine hw.eventually_congruent hr (fun z => z.2.1) (fun z => z.2.2.1.trans hLh.symm)
    (fun C hC' hCL => ?_) φ h0 htop
  have hev := (hL'.eventually_subset_complement hC' (hC ▸ hCL)).comap
    (fun z : {T : TangleB n 0 // T.IsStringLink p ∧ T.height = h ∧ T.IsMorse} => z.1)
  rw [Filter.comap_comap] at hev
  exact hev.mono fun z hz => hz z.2.1 (z.2.2.1.trans hLh'.symm)

namespace IsStringLink

/-- **Uniqueness of Milnor's invariants.**  A string link has at most one value of each
invariant. -/
theorem IsMilnorInvariant.eq {L : TangleB n 0} {hL : L.IsStringLink p} {J : List (Fin n)}
    {j : Fin n} {μ μ' : ℤ} (h : hL.IsMilnorInvariant J j μ) (h' : hL.IsMilnorInvariant J j μ') :
    μ = μ' := by
  obtain ⟨-, k, w, hk, hw, rfl⟩ := h
  obtain ⟨-, k', w', hk', hw', rfl⟩ := h'
  obtain ⟨top, htop, hhol⟩ := Kontsevich.Milnor.exists_holonomyHom_of_isMorse p
  choose φ h0 h1 h2 using fun z : {T : TangleB n 0 //
    T.IsStringLink p ∧ T.height = L.height ∧ T.IsMorse} => hhol z.1 z.2.1 z.2.2.2
  exact hL.magnus_repr_eq_of_eventually htop hw.1 hw'.1 rfl φ h0 (fun z => h2 z j)
    ((hw.eventually_congruent_near hk hL rfl rfl rfl φ h0 h1).and
      (hw'.eventually_congruent_near hk' hL rfl rfl rfl φ h0 h1))

/-- **Isotopy invariance of Milnor's invariants.**  Two string links over the same points that
are isotopic with fixed ends have the same values, when every string link over these points has
longitude words. -/
theorem IsMilnorInvariant.eq_of_fixedEndIsotopic {L L' : TangleB n 0} {hL : L.IsStringLink p}
    {hL' : L'.IsStringLink p} {J : List (Fin n)} {j : Fin n} {μ μ' : ℤ}
    (h : hL.IsMilnorInvariant J j μ) (h' : hL'.IsMilnorInvariant J j μ')
    (hex : ∀ (T : TangleB n 0) (hT : T.IsStringLink p),
      ∃ w, hT.IsZeroFramedLongitudeWord J.length j w)
    (hiso : L.FixedEndIsotopic L') : μ = μ' := by
  obtain ⟨-, k, w, hk, hw, rfl⟩ := h
  obtain ⟨-, k', w', hk', hw', rfl⟩ := h'
  obtain ⟨top, htop, hhol⟩ := Kontsevich.Milnor.exists_holonomyHom_of_isMorse p
  choose φ h0 h1 h2 using fun z : {T : TangleB n 0 //
    T.IsStringLink p ∧ T.height = L.height ∧ T.IsMorse} => hhol z.1 z.2.1 z.2.2.2
  obtain ⟨F, ⟨hFw, hFh, hFc, -⟩, hfix, hr0, hr1⟩ := hiso
  obtain ⟨e, τ, ψ, χ, hw0, hh0, harc, -⟩ := id hr0
  obtain ⟨-, -, -, -, -, hh1, -⟩ := id hr1
  let G : ℝ → TangleB n 0 := fun s => (F s).dropArcs e e.injective
  have hG : ∀ s, (G s).IsStringLink p := by
    refine fun s => ⟨(hFw s).trans (hw0.symm.trans hL.1), fun i => ?_⟩
    obtain ⟨-, e0, e1, he⟩ := harc i
    have he0 := he 0 ⟨le_rfl, zero_le_one⟩
    have he1 := he 1 ⟨zero_le_one, le_rfl⟩
    rw [e0] at he0
    rw [e1] at he1
    change (F s).arc (e i) 0 = (p i, 0, (F s).height) ∧ (F s).arc (e i) 1 = (p i, 0, 0)
    rw [(hfix s (e i)).1, (hfix s (e i)).2, he0, he1, hFh s, ← hh0]
    exact hL.2 i
  have hGh : ∀ s, (G s).height = L.height := fun s => (hFh s).trans hh0.symm
  have hGC : ∀ s, (G s).complement = (F s).complement := fun s => by
    have hcar : (G s).carrier = (F s).carrier := by
      simp only [carrier, iUnion_of_empty, union_empty]
      exact e.surjective.iUnion_comp fun i => (F s).arc i '' Icc (0 : ℝ) 1
    rw [complement, complement, hcar]
    rfl
  choose W hW using fun s => hex (G s) (hG s)
  set A : ℝ → Fin n → C(I, ℝ × ℝ × ℝ) := fun s => (G s).arcCurves with hA
  have hAc : Continuous A := continuous_pi fun i =>
    ContinuousMap.continuous_of_continuous_uncurry _
      ((hFc (e i)).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  let c : FreeGroup (Fin n) → ℤ := fun u =>
    (basisFreeMonoid ℤ (Fin n)).repr (component (gradedPart ℤ (Fin n)) J.length
      (FreeGroup.magnus ℤ (Fin n) u : GradedCompletion (gradedPart ℤ (Fin n))))
      (FreeMonoid.ofList J)
  have key : ∀ (s : ℝ) (u u' : FreeGroup (Fin n)),
      FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) u = 1 →
      FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) u' = 1 →
      (∀ᶠ z in comap (fun z => z.1.arcCurves) (𝓝 (A s)),
        IsCongruentWord top j J.length z.1 z.2.1 (φ z) u) →
      (∀ᶠ z in comap (fun z => z.1.arcCurves) (𝓝 (A s)),
        IsCongruentWord top j J.length z.1 z.2.1 (φ z) u') → c u = c u' := by
    intro s u u' hu hu' hcu hcu'
    exact (hG s).magnus_repr_eq_of_eventually htop hu hu' (hGh s) φ h0 (fun z => h2 z j)
      (hcu.and hcu')
  have near : ∀ (s : ℝ) {T : TangleB n 0} {hT : T.IsStringLink p} {q : ℕ}
      {u : FreeGroup (Fin n)}, hT.IsZeroFramedLongitudeWord q j u → J.length ≤ q →
      T.height = L.height → (G s).complement = T.complement →
      ∀ᶠ z in comap (fun z => z.1.arcCurves) (𝓝 (A s)),
        IsCongruentWord top j J.length z.1 z.2.1 (φ z) u := fun s {T hT q u} hu hq hTh hTC =>
    hu.eventually_congruent_near hq (hG s) hTh (hGh s) hTC φ h0 h1
  have hloc : IsLocallyConstant fun s => c (W s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    have hs := near s (hW s) le_rfl (hGh s) rfl
    obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.1 hs
    filter_upwards [hAc.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hS)] with s' hs'
    exact key s' _ _ (hW s').1 (hW s).1 (near s' (hW s') le_rfl (hGh s') rfl)
      (Filter.mem_comap.2 ⟨S, mem_interior_iff_mem_nhds.1 hs', hsub⟩)
  calc c w = c (W 0) := key 0 _ _ hw.1 (hW 0).1
        (near 0 hw hk rfl ((hGC 0).trans hr0.complement_eq_of_intervals.symm))
        (near 0 (hW 0) le_rfl (hGh 0) rfl)
    _ = c (W 1) := hloc.apply_eq_of_preconnectedSpace 0 1
    _ = c w' := key 1 _ _ (hW 1).1 hw'.1 (near 1 (hW 1) le_rfl (hGh 1) rfl)
        (near 1 hw' hk' (hh1.symm.trans
          ((hFh 1).trans hh0.symm))
          ((hGC 1).trans hr1.complement_eq_of_intervals))

end IsStringLink

end TangleB
