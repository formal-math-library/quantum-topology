/-
The zigzag from the indicator of a simplex to a form, by a partition of unity, and its integral.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.SimplexFrame
import Canon.Lemmas.Gauge.MilnorTorsion.SimplexIntegral

/-!
# The form of a simplex in a partition of unity

A partition of unity subordinate to the open stars of the vertices of a triangulation carries the
function which is one at a face `s` and zero at the other faces, through the complex of families
of forms, to a form for every set of vertices.  On the simplex `s` of dimension `q` the form of one
of its vertices has integral `(-1) ^ (q (q + 1) / 2)`: by Stokes' formula it is, up to signs, an
integral over one face, and so on down to the last vertex.

## Main definitions and results

* `Gauge.IsReidemeisterTorsion.formHomotopy ρ θ`: the homotopy of a family of forms.
* `Gauge.IsReidemeisterTorsion.simplexForm I ρ s p`: the forms of degree `p`.
* `Manifold.DeRhamPeriods.simplexIntegral_simplexForm`: the integral.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace IsReidemeisterTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {N p : ℕ}
  {ρ : Fin N → M → ℝ}

/-- The contracting homotopy of a family of forms, with functions as weights. -/
def formHomotopy (ρ : Fin N → M → ℝ)
    (θ : Finset (Fin N) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) (s : Finset (Fin N)) :
    (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸 := fun x =>
  cechHomotopy (fun w => ρ w x) (fun t => θ t x) s

/-- The homotopy as a sum of forms. -/
theorem formHomotopy_eq_sum
    (θ : Finset (Fin N) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) (s : Finset (Fin N)) :
    formHomotopy ρ θ s = ∑ w ∈ sᶜ, (-1 : ℝ) ^ (s.filter (· < w)).card •
      (fun x => ρ w x • θ (insert w s) x) := by
  funext x
  simp [formHomotopy, cechHomotopy, Finset.sum_apply, smul_smul]

variable [IsManifold I ∞ M]

/-- The homotopy of a family of smooth forms consists of smooth forms. -/
theorem isLieForm_formHomotopy (hρ : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ w)) {U : Set M}
    {θ : Finset (Fin N) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} {s : Finset (Fin N)}
    (h : ∀ w ∉ s, IsLieForm G U (θ (insert w s))) : IsLieForm G U (formHomotopy ρ θ s) := by
  rw [formHomotopy_eq_sum]
  exact isLieForm_sum _ fun w hw =>
    ((h w (Finset.mem_compl.1 hw)).funSMul (hρ w) fun y hy => Or.inl hy).smul _

variable (I) in
/-- The forms of degree `p` of the function which is one at `s` and zero at the other sets: each
is the exterior derivative of the homotopy of those of lower degree. -/
def simplexForm (ρ : Fin N → M → ℝ) (s : Finset (Fin N)) :
    (p : ℕ) → Finset (Fin N) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ
  | 0, t => fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0)
      (if t = s then 1 else 0)
  | p + 1, t => Manifold.extDeriv I (formHomotopy ρ (simplexForm ρ s p) t)

/-- The forms are smooth. -/
theorem isLieForm_simplexForm (hρ : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ w)) (s : Finset (Fin N)) :
    ∀ (p : ℕ) (t : Finset (Fin N)), IsLieForm (⊤ : Submonoid ℝ) univ (simplexForm I ρ s p t)
  | 0, t => isLieForm_top fun x _ => by
      rw [simplexForm, Manifold.formInChart_constOfIsEmpty]
      exact contDiffWithinAt_const
  | p + 1, t =>
      (isLieForm_formHomotopy hρ fun w _ => isLieForm_simplexForm hρ s p _).extDeriv isOpen_univ

omit [IsManifold I ∞ M] in
/-- The homotopy vanishes where the form of every larger set with non-zero weight does. -/
theorem formHomotopy_eq_zero {θ : Finset (Fin N) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {t : Finset (Fin N)} {x : M} (h : ∀ u ∉ t, ρ u x = 0 ∨ θ (insert u t) x = 0) :
    formHomotopy ρ θ t x = 0 :=
  Finset.sum_eq_zero fun u hu => by
    beta_reduce
    rcases h u (Finset.mem_compl.1 hu) with h | h
    · rw [h, mul_zero, zero_smul]
    · rw [h, smul_zero]

/-- Where the function of a vertex `w` of `s` vanishes, the forms of the sets without `w`
vanish. -/
theorem simplexForm_eq_zero {s : Finset (Fin N)} {w : Fin N} (hw : w ∈ s) {U : Set M}
    (hU : IsOpen U) (h : ∀ x ∈ U, ρ w x = 0) :
    ∀ (p : ℕ) (t : Finset (Fin N)), w ∉ t → ∀ x ∈ U, simplexForm I ρ s p t x = 0
  | 0, t, hwt, x, _ => by
    have hts : t ≠ s := fun h => hwt (h ▸ hw)
    simp only [simplexForm, if_neg hts]
    rfl
  | p + 1, t, hwt, x, hx => by
    have h0 : ∀ y ∈ U, formHomotopy ρ (simplexForm I ρ s p) t y =
        (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) y := fun y hy =>
      formHomotopy_eq_zero fun u hu => by
        by_cases huw : u = w
        · exact Or.inl (huw ▸ h y hy)
        · exact Or.inr (simplexForm_eq_zero hw hU h p _ (by simp [hwt, Ne.symm huw]) y hy)
    rw [simplexForm, Manifold.extDeriv_congr_of_eqOn hU h0 hx,
      Manifold.LocalCohomology.extDeriv_zero_apply]

/-- The forms are closed. -/
theorem extDeriv_simplexForm (hρ : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ w)) (s t : Finset (Fin N))
    (x : M) :
    ∀ p : ℕ, Manifold.extDeriv I (simplexForm I ρ s p t) x = 0
  | 0 => by
    ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, simplexForm, Manifold.extDeriv_constOfIsEmpty_apply _ _ mdifferentiableAt_const,
      mfderiv_const]
    rfl
  | p + 1 => Manifold.extDeriv_extDeriv_apply isOpen_univ
      (fun y hy => (isLieForm_formHomotopy hρ (fun w _ => isLieForm_simplexForm hρ s p _) y hy).1)
      (mem_univ x)

/-- Where the functions of the vertices of `s` add up to one and the others vanish, the forms of
the subsets of `s` are the alternating sums of their homotopies. -/
theorem cechSum_formHomotopy_simplexForm {s : Finset (Fin N)}
    (hρ : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ w)) {U : Set M} (hU : IsOpen U)
    (h1 : ∀ x ∈ U, ∑ w, ρ w x = 1) (h0 : ∀ w ∉ s, ∀ x ∈ U, ρ w x = 0) {t : Finset (Fin N)}
    (hts : t ⊆ s) (ht : t.card + p = s.card) {x : M} (hx : x ∈ U) :
    cechSum (fun t => formHomotopy ρ (simplexForm I ρ s p) t x) t = simplexForm I ρ s p t x := by
  have key : ∀ {p : ℕ}, (∀ t ⊆ s, t.card + p = s.card + 1 → ∀ x ∈ U,
        cechSum (fun t => simplexForm I ρ s p t x) t = 0) →
      ∀ t ⊆ s, t.card + p = s.card → ∀ x ∈ U,
        cechSum (fun t => formHomotopy ρ (simplexForm I ρ s p) t x) t =
          simplexForm I ρ s p t x := fun h t hts ht x hx =>
    cechSum_cechHomotopy (h1 x hx) fun w hw hwx => by
      have hws : w ∈ s := by_contra fun hws => hwx (h0 w hws x hx)
      exact h _ (Finset.insert_subset hws hts)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hw)]; omega) x hx
  refine key ?_ t hts ht x hx
  clear hx ht hts
  induction p with
  | zero => exact fun t hts ht => absurd (Finset.card_le_card hts) (by omega)
  | succ p ih =>
    intro t hts ht x hx
    have h2 : ∀ y ∈ U, (∑ v ∈ t, (-1 : ℝ) ^ (t.filter (· < v)).card •
        formHomotopy ρ (simplexForm I ρ s p) (t.erase v)) y = simplexForm I ρ s p t y :=
      fun y hy => by
        rw [← key ih t hts (by omega) y hy]
        simp [cechSum, Finset.sum_apply]
    have h3 := Manifold.extDeriv_congr_of_eqOn hU h2 hx
    rw [extDeriv_simplexForm hρ, extDeriv_sum_smul_apply (G := ⊤) (U := univ) _ _
      (fun v _ => isLieForm_formHomotopy hρ fun w _ => isLieForm_simplexForm hρ s p _)
      (mem_univ x)] at h3
    exact h3

end IsReidemeisterTorsion

end

end Gauge

namespace Manifold.DeRhamPeriods

open Gauge Gauge.IsReidemeisterTorsion Set AbstractSimplicialComplex MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : TriangulationB M} {n : ℕ} {ρ : Fin T.numVertices → M → ℝ}

omit [IsManifold I ∞ M] in
/-- The integral over a simplex of a multiple of a form. -/
theorem simplexIntegral_smul (t : T.Simplex n) (c : ℝ)
    (η : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ) :
    simplexIntegral I t (c • η) = c * simplexIntegral I t η :=
  integral_const_mul c _

omit [IsManifold I ∞ M] in
/-- The integral over a simplex of dimension zero. -/
theorem simplexIntegral_zero_form (t : T.Simplex 0) (c : ℝ) :
    simplexIntegral I t (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x)
      (Fin 0) c) = c := by
  have hS : affineSimplex 0 = (univ : Set (Fin 0 → ℝ)) :=
    eq_univ_of_forall fun x => ⟨fun j => j.elim0, by simp⟩
  change ∫ _ in affineSimplex 0, c = c
  rw [hS, Measure.restrict_univ, integral_const, measureReal_def, volume_pi, Measure.pi_empty_univ,
    ENNReal.toReal_one, one_smul]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- **The integral of the form of a simplex.** -/
theorem simplexIntegral_simplexForm (hT : T.IsOfClass I 1) (hρ : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ w))
    (hsum : ∀ x, ∑ w, ρ w x = 1) (hsupp : ∀ w, tsupport (ρ w) ⊆ openStarB T {w})
    (s : Finset (Fin T.numVertices)) :
    ∀ (n : ℕ) (t : T.Simplex n), t.1 ⊆ s → (∀ u ∈ s, u ∉ t.1 → ∀ v ∈ t.1, u < v) →
      ∀ v ∈ t.1, (∀ u ∈ t.1, v ≤ u) →
        simplexIntegral I t (simplexForm I ρ s n (insert v (s \ t.1))) =
          (-1) ^ (n * (s \ t.1).card + n * (n + 1) / 2)
  | 0, t, hts, hlow, v, hv, hmin => by
    have ht : t.1 = {v} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 t.2.2
      rw [hw] at hv ⊢
      rw [Finset.mem_singleton.1 hv]
    have hs : insert v (s \ t.1) = s := by
      rw [ht, Finset.sdiff_singleton_eq_erase, Finset.insert_erase (hts hv)]
    rw [hs]
    simp only [simplexForm, if_pos, zero_mul, Nat.zero_div, add_zero, pow_zero]
    exact simplexIntegral_zero_form t 1
  | n + 1, t, hts, hlow, v, hv, hmin => by
    have hvan : ∀ {K : Finset (Fin T.numVertices)} {w : Fin T.numVertices}, w ∈ s → w ∉ K →
        ∀ x ∉ tsupport (ρ w), formHomotopy ρ (simplexForm I ρ s n) K x = 0 :=
      fun {K w} hws hwK x hx => formHomotopy_eq_zero fun u _ => by
        by_cases huw : u = w
        · exact Or.inl (huw ▸ image_eq_zero_of_notMem_tsupport hx)
        · exact Or.inr (simplexForm_eq_zero hws (isClosed_tsupport _).isOpen_compl
            (fun y hy => image_eq_zero_of_notMem_tsupport hy) n _ (by simp [hwK, Ne.symm huw]) x hx)
    have hv0 : t.vertex 0 = v := by
      refine le_antisymm ?_ (hmin _ (Finset.orderEmbOfFin_mem _ _ _))
      obtain ⟨j, rfl⟩ : v ∈ range t.vertex := by
        rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]
        exact hv
      exact t.vertex.monotone (Fin.zero_le j)
    set J := insert v (s \ t.1) with hJ
    have hmem : ∀ i, t.vertex i ∈ t.1 := Finset.orderEmbOfFin_mem _ _
    have ht' : (t.face 0).1 = t.1.erase v := by
      rw [← hv0]
      rfl
    have hJt : s \ (t.face 0).1 = J := by rw [ht', Finset.sdiff_erase (hts hv)]
    have hsucc : ∀ i : Fin (n + 1), simplexIntegral I (t.face i.succ)
        (formHomotopy ρ (simplexForm I ρ s n) J) = 0 := fun i => by
      rw [simplexIntegral_congr (η' := 0) _ fun x hx _ => ?_, ← zero_smul ℝ
        (0 : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ), simplexIntegral_smul, zero_mul]
      refine hvan (hts (hmem i.succ)) ?_ x fun hxs => notMem_openStar_of_mem_range _ hx
        (Finset.notMem_erase _ _) (hsupp _ hxs)
      simp only [hJ, Finset.mem_insert, Finset.mem_sdiff, hmem, not_true, and_false, or_false]
      exact fun h => i.succ_ne_zero (t.vertex.injective (h.trans hv0.symm))
    rw [simplexForm, simplexIntegral_extDeriv hT t isOpen_univ (subset_univ _) fun x hx =>
      (isLieForm_formHomotopy hρ (fun w _ => isLieForm_simplexForm hρ s n _) x hx).1,
      Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by rw [hsucc, mul_zero], add_zero,
      Fin.val_zero, pow_zero, one_mul]
    have hlow' : ∀ u ∈ s, u ∉ (t.face 0).1 → ∀ w ∈ (t.face 0).1, u < w := by
      rw [ht']
      intro u hu hut w hw
      by_cases h : u ∈ t.1
      · have huv : u = v := by_contra fun huv => hut (Finset.mem_erase.2 ⟨huv, h⟩)
        exact huv ▸ lt_of_le_of_ne (hmin w (Finset.mem_of_mem_erase hw))
          (Finset.ne_of_mem_erase hw).symm
      · exact hlow u hu h w (Finset.mem_of_mem_erase hw)
    have hsub : (t.face 0).1 ⊆ s := (Finset.erase_subset _ _).trans hts
    have hmem' : (t.face 0).vertex 0 ∈ (t.face 0).1 := Finset.orderEmbOfFin_mem _ _ _
    have hmin' : ∀ u ∈ (t.face 0).1, (t.face 0).vertex 0 ≤ u := by
      intro u hu
      obtain ⟨j, rfl⟩ : u ∈ range (t.face 0).vertex := by
        rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]
        exact hu
      exact (t.face 0).vertex.monotone (Fin.zero_le j)
    have ih := simplexIntegral_simplexForm hT hρ hsum hsupp s n (t.face 0) hsub hlow' _ hmem' hmin'
    rw [hJt] at ih
    set v' := (t.face 0).vertex 0 with hv'
    have hvJ : v' ∉ J := fun h => (Finset.mem_sdiff.1 (hJt ▸ h)).2 hmem'
    have hJs : J ⊆ s := hJt ▸ Finset.sdiff_subset
    have hkey : simplexIntegral I (t.face 0) (simplexForm I ρ s n (insert v' J)) =
        (-1) ^ J.card * simplexIntegral I (t.face 0) (formHomotopy ρ (simplexForm I ρ s n) J) := by
      rw [← simplexIntegral_smul]
      refine simplexIntegral_congr _ fun x hx _ => ?_
      have hx' : ∀ w ∉ (t.face 0).1, x ∉ tsupport (ρ w) := fun w hw hxw =>
        notMem_openStar_of_mem_range _ hx hw (hsupp w hxw)
      rw [← cechSum_formHomotopy_simplexForm (U := {x | ∀ w ∉ s, x ∉ tsupport (ρ w)}) hρ ?_
        (fun x _ => hsum x) (fun w hw x hx => image_eq_zero_of_notMem_tsupport (hx w hw))
        (Finset.insert_subset (hsub hmem') hJs) ?_ fun w hw => hx' w fun h => hw (hsub h)]
      · rw [cechSum, Finset.sum_eq_single v']
        · have hf : (insert v' J).filter (· < v') = J := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_insert]
            refine ⟨fun h => h.1.resolve_left h.2.ne, fun h => ⟨Or.inr h, ?_⟩⟩
            obtain ⟨hws, hwt⟩ := Finset.mem_sdiff.1 (hJt ▸ h)
            exact hlow' w hws hwt v' hmem'
          rw [hf, Finset.erase_insert hvJ]
          rfl
        · intro u hu huv
          have huJ : u ∈ J := (Finset.mem_insert.1 hu).resolve_left huv
          rw [hvan (hJs huJ) (Finset.notMem_erase u _) x
            (hx' u (Finset.mem_sdiff.1 (hJt ▸ huJ)).2), smul_zero]
        · exact fun h => absurd (Finset.mem_insert_self _ _) h
      · have hU : {x | ∀ w ∉ s, x ∉ tsupport (ρ w)} = ⋂ w ∈ sᶜ, (tsupport (ρ w))ᶜ := by
          ext
          simp
        rw [hU]
        exact isOpen_biInter_finset fun w _ => (isClosed_tsupport _).isOpen_compl
      · have h1 := Finset.card_sdiff_add_card_eq_card hsub
        rw [hJt, (t.face 0).2.2] at h1
        rw [Finset.card_insert_of_notMem hvJ]
        omega
    have hcard : J.card = (s \ t.1).card + 1 :=
      Finset.card_insert_of_notMem fun h => (Finset.mem_sdiff.1 h).2 hv
    have hdiv : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
        Nat.add_mul_div_left _ _ two_pos]
    have hsq : ((-1 : ℝ) ^ J.card) * (-1) ^ J.card = 1 := by rw [← mul_pow]; norm_num
    have hX : simplexIntegral I (t.face 0) (formHomotopy ρ (simplexForm I ρ s n) J) =
        (-1) ^ J.card * (-1) ^ (n * J.card + n * (n + 1) / 2) := by
      rw [← ih, hkey, ← mul_assoc, hsq, one_mul]
    rw [hX, hcard, ← pow_add, hdiv]
    generalize n * (n + 1) / 2 = m
    congr 1
    ring

end Manifold.DeRhamPeriods
