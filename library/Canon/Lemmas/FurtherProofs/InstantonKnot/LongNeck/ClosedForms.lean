/-
The forms of points and surfaces on closed four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OperatorForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProperIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ClosedTransfer

/-!
# Points and surfaces on closed manifolds with long necks

On a closed four-manifold with a long neck the integral of the form of a point over the solutions is
that of the form of a point in a slice of the neck, which is a form on one half.  The same is true
for two surfaces, one in a slice in the left half and one in a slice in the right half.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.integral_wedge_pointForm`,
  `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.integral_one_wedge_pointForm`: a point.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.integral_wedge_surfaceForm`: two surfaces.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {X : LongNeck T' s T'' s' T r} (hX : X.JoinsEnds F W' W'') (k : η) {t t' a : ℝ}
include hX

section Slices

variable {d : ℕ} (Ω : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) d)

omit [FiniteDimensional ℝ E] in
/-- **Forms on a slice in the left half** as forms on the whole. -/
theorem JoinsEnds.comap_leftSection_slice (ht : 0 < t) (ht' : t ≤ r + 4) :
    (Ω.comap (sliceForm (W'.endAt (.inl k)).map t)).comap (X.leftSection FormSpace) =
      Ω.comap (sliceForm ((W'.endAt (.inl k)).map.trans X.left) t) := by
  have h (A : M → FormSpace) : sliceForm (W'.endAt (.inl k)).map t (X.leftSection FormSpace A) =
      sliceForm ((W'.endAt (.inl k)).map.trans X.left) t A := funext fun y => by
    refine congrArg (tailForm 3 ℍ[ℝ]) (X.leftSection_apply A ?_)
    refine hX.isEndTime_left.apply_inl_le (by linarith [X.pos]) k (p := (t, y)) ?_ ?_
    · exact ht.trans_eq (one_mul t).symm
    · exact (one_mul t).trans_le (ht'.trans_eq (by ring))
  refine funext fun A => AlternatingMap.ext fun a => ?_
  have h1 := congr (congrArg (fun B => ⇑(Ω B)) (h A)) (funext fun i => h (a i))
  exact h1

omit [FiniteDimensional ℝ E] in
/-- **Forms on a slice in the right half** as forms on the whole. -/
theorem JoinsEnds.comap_rightSection_slice (ht : 3 < t) (ht' : t ≤ r + 4) (htr : t < 2 * r + 3) :
    (Ω.comap (sliceForm (W''.endAt (.inl k)).map (-t))).comap (X.swap.leftSection FormSpace) =
      Ω.comap (sliceForm ((W'.endAt (.inl k)).map.trans X.left) (2 * r + 6 - t)) := by
  have h (A : M → FormSpace) :
      sliceForm (W''.endAt (.inl k)).map (-t) (X.swap.leftSection FormSpace A) =
        sliceForm ((W'.endAt (.inl k)).map.trans X.left) (2 * r + 6 - t) A := funext fun y => by
    refine congrArg (tailForm 3 ℍ[ℝ]) ((X.swap.leftSection_apply A ?_).trans (congrArg A ?_))
    · refine hX.isEndTime_right.apply_inl_le (by linarith [X.pos]) k (p := (-t, y)) ?_ ?_
      · show 0 < -1 * -t
        linarith
      · show -1 * -t ≤ r + 1 + 3
        linarith
    · refine Eq.trans ?_ (hX.apply_neck k (2 * r + 6 - t) y ⟨by linarith, by linarith⟩).symm
      exact congrArg (fun t => X.right ((W''.endAt (.inl k)).map (t, y))) (by ring)
  refine funext fun A => AlternatingMap.ext fun a => ?_
  have h1 := congr (congrArg (fun B => ⇑(Ω B)) (h A)) (funext fun i => h (a i))
  exact h1

omit [FiniteDimensional ℝ E] in
/-- The product of a form on a slice in the left half with the constant one. -/
theorem JoinsEnds.wedge_slice_one (ht : 0 < t) (ht' : t ≤ r + 4) :
    X.wedge (Ω.comap (sliceForm (W'.endAt (.inl k)).map t)) (fun _ =>
        AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ)) =
      Ω.comap (sliceForm ((W'.endAt (.inl k)).map.trans X.left) t) := by
  refine funext fun A => AlternatingMap.ext fun a => ?_
  refine (SectionForm.wedge_apply_of_eq_zero fun _ _ m => m.elim0).trans ?_
  rw [hX.comap_leftSection_slice k _ ht ht']
  exact mul_one _

variable {Ω} [J.Boundaryless]

/-- **Forms on the slices of a neck** as forms on the whole. -/
theorem JoinsEnds.isExtDeriv_slice (ht : t ∈ Ioo 0 (2 * r + 3))
    (hΩ : (K k).bundle.forms.IsExtDeriv (K k).bundle.irreducibles Ω 0)
    (hΩb : (K k).bundle.IsBasic (K k).bundle.irreducibles Ω) :
    F.forms.IsExtDeriv
        {A | sliceForm ((W'.endAt (.inl k)).map.trans X.left) t A ∈ (K k).bundle.irreducibles}
        (Ω.comap (sliceForm ((W'.endAt (.inl k)).map.trans X.left) t)) 0 ∧
      F.IsBasic
        {A | sliceForm ((W'.endAt (.inl k)).map.trans X.left) t A ∈ (K k).bundle.irreducibles}
        (Ω.comap (sliceForm ((W'.endAt (.inl k)).map.trans X.left) t)) := by
  have hj := (W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left
  have hs (y : (K k).Slice) : (t, y) ∈ ((W'.endAt (.inl k)).map.trans X.left).source :=
    hX.source_eq k ▸ ⟨ht, mem_univ y⟩
  exact ⟨hΩ.comap fun hU hB hB' => ⟨(isSmoothFamily_sliceForm hj hs hU hB).1, fun p hp => hB' hp,
    (isSmoothFamily_sliceForm hj hs hU hB).2⟩, hΩb.comap_slice hj hs⟩

end Slices

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [J.Boundaryless] [IsEmpty κ] [IsEmpty κ']
  (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) (x : ∀ k, (Sum.elim N N' k).CriticalClass)
  {P : Perturbation F} {o : (P.family Unit).Signs univ} (hP : P.IsSmoothTerm)
  (hreg : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint 4 A)
  (hp : (P.family Unit).IsProperAt ()) (ho : o.IsInvariant)
  (hA : ∀ A, F.IsSolution P.toFun A → A ∈ X.sliceIrreducibles F W' a) (ha : 3 < a)
include hP hreg hp ho hA ha

/-- **Products of forms on slices** in the two halves of a neck have integrals. -/
theorem JoinsEnds.isIntegrable_wedge_slice {m n : ℕ} (hmn : m + n = 4)
    {Ω : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) m}
    {Ω' : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) n}
    (hΩ : (K k).bundle.forms.IsExtDeriv (K k).bundle.irreducibles Ω 0)
    (hΩb : (K k).bundle.IsBasic (K k).bundle.irreducibles Ω)
    (hΩ' : (K k).bundle.forms.IsExtDeriv (K k).bundle.irreducibles Ω' 0)
    (hΩb' : (K k).bundle.IsBasic (K k).bundle.irreducibles Ω') (ht : t ∈ Ioo a (r + 4))
    (ht' : t' ∈ Ioo a (r + 4)) (har : a ≤ r + 2) :
    W.IsIntegrable (P := P) (x := x) (o.mono fun _ _ => trivial)
      (X.wedge (Ω.comap (sliceForm (W'.endAt (.inl k)).map t))
        (Ω'.comap (sliceForm (W''.endAt (.inl k)).map (-t')))) := by
  have h1 := congrArg₂ SectionForm.wedge
    (hX.comap_leftSection_slice k Ω (by linarith [ht.1]) ht.2.le)
    (hX.comap_rightSection_slice k Ω' (by linarith [ht'.1]) ht'.2.le (by linarith [ht'.2]))
  have h2 := hX.isExtDeriv_slice k (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hΩ hΩb
  have h3 := hX.isExtDeriv_slice k (t := 2 * r + 6 - t') ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    hΩ' hΩb'
  exact (congrArg _ h1).mpr (W.isIntegrable_of_isProperAt x hP hp ho (𝒟 := _ ∩ _) (fun A h =>
    ⟨(hA A h).2 k t ⟨ht.1.le, by linarith [ht.2]⟩,
      (hA A h).2 k (2 * r + 6 - t') ⟨by linarith [ht'.2], by linarith [ht'.1]⟩⟩) (by omega)
    (hmn ▸ hreg) ((h2.2.mono inter_subset_left).wedge (h3.2.mono inter_subset_right))
      ((h2.1.mono inter_subset_left).wedge (h3.1.mono inter_subset_right)))

/-- **Forms on slices** in the left half of a neck have integrals. -/
theorem JoinsEnds.isIntegrable_slice_wedge_one
    {Ω : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) 4}
    (hΩ : (K k).bundle.forms.IsExtDeriv (K k).bundle.irreducibles Ω 0)
    (hΩb : (K k).bundle.IsBasic (K k).bundle.irreducibles Ω) (ht : t ∈ Icc a (2 * r + 6 - a))
    (ht' : t ≤ r + 4) : W.IsIntegrable (P := P) (x := x) (o.mono fun _ _ => trivial)
      (X.wedge (Ω.comap (sliceForm (W'.endAt (.inl k)).map t)) fun _ =>
        AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ)) := by
  have h1 := hX.isExtDeriv_slice k (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hΩ hΩb
  exact (congrArg _ (hX.wedge_slice_one k Ω (by linarith [ht.1]) ht')).mpr
    (W.isIntegrable_of_isProperAt x hP hp ho (fun A h => (hA A h).2 k t ht) (by norm_num) hreg h1.2
      h1.1)

/-- **The form of a point** on a closed manifold with a long neck has the same integral as that of a
point in a slice of the neck. -/
theorem JoinsEnds.integral_pointForm [ConnectedSpace M] [ConnectedSpace (K k).Slice]
    (ht : t ∈ Icc a (2 * r + 6 - a)) :
    W.integral (P := P) (x := x) (o.mono fun _ _ => trivial)
      ((K k).pointForm.comap (sliceForm ((W'.endAt (.inl k)).map.trans X.left) t)) =
      ((T.volume.real univ)⁻¹ *
        P.problem.integral univ o.sgn (F.pointClassForm.onPairs Unit) : ℝ) := by
  have hj := (W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left
  have hs (y : (K k).Slice) : (t, y) ∈ ((W'.endAt (.inl k)).map.trans X.left).source :=
    hX.source_eq k ▸ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ y⟩
  obtain ⟨γ, hγ, hγb⟩ := exists_isExtDeriv_pointClassForm_slice_sub (F := F)
    (G := (K k).bundle) hj hs
  have h2 := (isBasic_pointClassForm (F := (K k).bundle)).const_smul
    ((K k).frame.volume.real univ)⁻¹
  refine (W.integral_eq_of_isProperAt x hP hreg hp ho
    (𝒟 := F.irreducibles ∩
      {A | sliceForm ((W'.endAt (.inl k)).map.trans X.left) t A ∈ (K k).bundle.irreducibles})
    (fun A h => ⟨(hreg A h).mem_irreducibles h.isConnection, (hA A h).2 k t ht⟩) hγb
    ((isBasic_pointClassForm.const_smul _).mono inter_subset_left)
    ((h2.comap_slice hj hs).mono inter_subset_right) hγ
    ((isExtDeriv_pointClassForm.const_smul _).mono inter_subset_left)).trans ?_
  refine congrArg Complex.ofReal (Eq.trans (integral_congr_ae (ae_of_all _ fun q => ?_))
    (integral_const_mul _ _))
  exact mul_left_comm _ _ _

/-- The point in the slice at the time `t`, which gives a form on the left half. -/
theorem JoinsEnds.integral_wedge_pointForm [ConnectedSpace M] [ConnectedSpace (K k).Slice]
    (ht : t ∈ Icc a (2 * r + 6 - a)) (ht' : t ≤ r + 4) :
    W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge
      ((K k).pointForm.comap (sliceForm (W'.endAt (.inl k)).map t)) fun _ =>
        AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ)) =
      ((T.volume.real univ)⁻¹ *
        P.problem.integral univ o.sgn (F.pointClassForm.onPairs Unit) : ℝ) :=
  (congrArg _ (hX.wedge_slice_one k _ (by linarith [ht.1]) ht')).trans
    (hX.integral_pointForm k W x hP hreg hp ho hA ha ht)

/-- The point in the slice at the time `-t`, which gives a form on the right half. -/
theorem JoinsEnds.integral_one_wedge_pointForm [ConnectedSpace M] [ConnectedSpace (K k).Slice]
    (ht : t ∈ Icc a (2 * r + 6 - a)) (ht' : t ≤ r + 4) :
    W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge
      (fun _ => AlternatingMap.constOfIsEmpty ℝ (L → FormSpace) (Fin 0) (1 : ℝ))
        ((K k).pointForm.comap (sliceForm (W''.endAt (.inl k)).map (-t)))) =
      ((T.volume.real univ)⁻¹ *
        P.problem.integral univ o.sgn (F.pointClassForm.onPairs Unit) : ℝ) := by
  refine (W.integral_one_wedge _ _).trans ((congrArg _ (hX.comap_rightSection_slice k _
    (by linarith [ht.1]) ht' (by linarith [ht.2]))).trans
      (hX.integral_pointForm k W x hP hreg hp ho hA ha ⟨by linarith [ht.2], by linarith [ht.1]⟩))

/-- **Two surfaces** on a closed manifold with a long neck.  If they are homologous to those in the
slices, the product of their forms has the same integral as that of one in the left half and one in
the right half. -/
theorem JoinsEnds.integral_wedge_surfaceForm {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ' : HasCompactSupport ρ) (hρa : tsupport ρ ⊆ Ioo a (2 * r + 6 - a)) (hρ1 : ∫ t, ρ t = 1)
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β)
    {β₀ : (K k).Slice → PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ}
    (hβ₀ : IsClosedBivector (K k).frame β₀)
    {ζ : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hζ : IsTrivector T ζ) (hβζ : ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
      ∫ t, ρ t * ∫ y, ∑ i, ∑ m, β₀ y i m * c (X.left ((W'.endAt (.inl k)).map (t, y)))
          i.succ m.succ ∂(K k).frame.volume =
        ∫ x, ∑ i, ∑ m, β x i m * c x i m ∂T.volume + ∫ x, ∑ i, ∑ m,
          (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i m * c x i m ∂T.volume)
    (ht : t ∈ Ioo a (r + 4)) (ht' : t' ∈ Ioo a (r + 4)) (har : a ≤ r + 2) :
    W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge
      (((K k).bundle.surfaceForm β₀).comap (sliceForm (W'.endAt (.inl k)).map t))
      (((K k).bundle.surfaceForm β₀).comap (sliceForm (W''.endAt (.inl k)).map (-t')))) =
      (P.problem.integral univ o.sgn
        (((F.surfaceForm β).wedge (F.surfaceForm β)).onPairs Unit) : ℝ) := by
  have hj := (W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left
  have hs : Ioo a (2 * r + 6 - a) ×ˢ univ ⊆ ((W'.endAt (.inl k)).map.trans X.left).source :=
    hX.source_eq k ▸ prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl
  have h1 : X.wedge (((K k).bundle.surfaceForm β₀).comap (sliceForm (W'.endAt (.inl k)).map t))
      (((K k).bundle.surfaceForm β₀).comap (sliceForm (W''.endAt (.inl k)).map (-t'))) =
        (((K k).bundle.surfaceForm β₀).comap (sliceForm ((W'.endAt (.inl k)).map.trans X.left)
          t)).wedge (((K k).bundle.surfaceForm β₀).comap
            (sliceForm ((W'.endAt (.inl k)).map.trans X.left) (2 * r + 6 - t'))) :=
    congrArg₂ SectionForm.wedge (hX.comap_leftSection_slice k _ (by linarith [ht.1]) ht.2.le)
      (hX.comap_rightSection_slice k _ (by linarith [ht'.1]) ht'.2.le (by linarith [ht'.2]))
  set j := (W'.endAt (.inl k)).map.trans X.left
  have h2 {t : ℝ} (ht : t ∈ Ioo a (2 * r + 6 - a)) := exists_isExtDeriv_surfaceForm_slice_sub
    (F := F) (G := (K k).bundle) hj hs isOpen_Ioo (convex_Ioo _ _) ht hρ hρ' hρa hρ1 hβ hβ₀ hζ hβζ
  set 𝒟 := F.irreducibles ∩
    {A | ∀ t ∈ Ioo a (2 * r + 6 - a), sliceForm j t A ∈ (K k).bundle.irreducibles}
  have ht₁ : t ∈ Ioo a (2 * r + 6 - a) := ⟨ht.1, by linarith [ht.2]⟩
  have ht₂ : 2 * r + 6 - t' ∈ Ioo a (2 * r + 6 - a) := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  obtain ⟨γ₁, h3, h3'⟩ := h2 ht₁
  obtain ⟨γ₂, h4, h4'⟩ := h2 ht₂
  have h5 : F.forms.IsExtDeriv 𝒟 (F.surfaceForm β) 0 :=
    (isExtDeriv_surfaceForm hβ).mono inter_subset_left
  have h5' : F.IsBasic 𝒟 (F.surfaceForm β) := (isBasic_surfaceForm hβ).mono inter_subset_left
  have h6 {t : ℝ} (ht : t ∈ Ioo a (2 * r + 6 - a)) :
      F.IsBasic 𝒟 (((K k).bundle.surfaceForm β₀).comap (sliceForm j t)) :=
    ((isBasic_surfaceForm hβ₀).comap_slice hj fun y => hs ⟨ht, mem_univ y⟩).mono
      fun A hA => hA.2 t ht
  obtain ⟨γ, h7, h7'⟩ := exists_isExtDeriv_wedge_sub h5 h5' (h6 ht₁) h3 h3' h4 h4'
  rw [h1]
  exact W.integral_eq_of_isProperAt x hP hreg hp ho (𝒟 := 𝒟) (fun A h =>
    ⟨(hreg A h).mem_irreducibles h.isConnection, fun t ht => (hA A h).2 k t ⟨ht.1.le, ht.2.le⟩⟩)
    h7' (h5'.wedge h5') ((h6 ht₁).wedge (h6 ht₂)) h7 (h5.wedge h5)

end LongNeck

end FurtherProofs.InstantonKnot
