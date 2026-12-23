/-
The complement of two tubes in a cylinder as a bordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.CapCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Caps
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.EndForms
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.TubeSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ClosedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.DividedCylinders
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FixedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerBordisms

/-!
# A cylinder without two tubes

Two tubes about copies of the surface `S` are removed from the cylinder over a closed
three-orbifold.  The numbers of solutions on the rest, multiplied by the square of that on the
product of `S` and a disc, are the unit matrix, up to a boundary.

## Main result

* `FurtherProofs.Orbifold.Join.IsCollared.sub_mem_range_boundary`
-/

open scoped Manifold Quaternion
open Set Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far)
open OrbifoldSpace

/-- Without trajectories there are no boundaries. -/
private theorem eq_of_sub_mem {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry}
    {r : ι → ℕ} {r' : κ → ℕ} {c c' : OrbitEntries S S'}
    (h : c - c' ∈ (OrbitEntries.boundary r r').range)
    (hS : ∀ i, (S i).differential = 0) (hS' : ∀ k, (S' k).differential = 0) : c = c' := by
  obtain ⟨x, hx⟩ := h
  refine sub_eq_zero.1 (hx.symm.trans (funext₂ fun s t => ?_))
  show x.differentialRight r s t + x.differentialLeft r' s t = 0
  simp [OrbitEntries.differentialRight, OrbitEntries.differentialLeft, signedSum, hS, hS']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {S Y : Type}
  [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3}
  {TS : MetricFrame J S 2} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {ι η : Type} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] {N : ι → FloerSlice}
  {K : η → FloerSlice} {SN : ∀ j, (N j).Symmetry} {SK : ∀ j, (K j).Symmetry}
  {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {k : ∀ j, (K j).Space → S × Circle} {n : ∀ j, (K j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ} {ξ : S → ℍ[ℝ]} {b : ℝ} {ρ : ι → ℕ} {σ : η ⊕ η → ℕ}

omit [J.Boundaryless] [CompactSpace S] [T2Space Y] [CompactSpace Y] [Fintype ι] [DecidableEq ι] in
/-- The number of solutions on two tubes is the square of that on one. -/
private theorem count_caps (hu : IsCollared G F u SN y m α) (hK : IsRingSymmetry G SK k n)
    {D : Bordism (Sum.elim noSlice (Sum.elim K K))
      (Sum.elim noSlice noSlice : Empty ⊕ Empty → FloerSlice)} {a R}
    (hD : D.IsPart F.cylinder (⋃ q, tube (u q) '' {p | ‖toPlane p‖ < exp π})
      (Sum.rec (fun i => i.elim)
        (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
          fun j p => tube (u true) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2))))
      (Sum.rec (fun i => i.elim) fun i => i.elim)
      (Sum.rec (fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2))
      (Sum.rec (fun i => i.elim) fun i => i.elim) a R)
    {w₀ : D.OrientingForm (Sum.rec noSymmetry (Sum.rec SK SK)) (Sum.rec noSymmetry noSymmetry)}
    (hw₀ : w₀.IsFrom T.cylinder a α) {r r' c₀} (hc₀ : D.IsOrbitCount r r' w₀ c₀)
    {C : Bordism (Sum.elim K noSlice) (Sum.elim noSlice noSlice : Empty ⊕ Empty → FloerSlice)}
    {a' V'}
    (hC : C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < exp π}
      (Sum.rec (fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun i => i.elim) a' V')
    {w' : C.OrientingForm (Sum.rec SK noSymmetry) (Sum.rec noSymmetry noSymmetry)}
    (hw' : w'.IsFrom TS.cylinder.cylinder a' fun _ => areaForm) {s s' c'}
    (hc' : C.IsOrbitCount s s' w' c') (κ : ∀ j, (SK j).Orbit) :
    c₀ (Sum.rec isEmptyElim (Sum.rec κ κ)) isEmptyElim =
      c' (Sum.rec κ isEmptyElim) isEmptyElim ^ 2 := by
  have hα := hu.isOrientingForm
  have hSK (j : η) : (SK j).differential = 0 := (SK j).differential_eq_zero (hK.degree_eq j)
  obtain ⟨P, C₁, C₂, left, right, d, d', b, a₁, a₂, V, V₁, V₂, hP, hl, hr, hPp, h1, h2⟩ :=
    exists_caps hu.isPair hu.agreesAlong hD
  -- two-forms
  obtain ⟨w₁, hw₁⟩ := h1.exists_orientingForm (S := Sum.rec SK noSymmetry)
    (S' := Sum.rec noSymmetry noSymmetry) isOrientingForm_areaForm (hw'.isFormNear_incoming hC)
    (hw'.isFormNear_outgoing hC)
  obtain ⟨w₂, hw₂⟩ := h2.exists_orientingForm (S := Sum.rec SK noSymmetry)
    (S' := Sum.rec noSymmetry noSymmetry) isOrientingForm_areaForm (hw'.isFormNear_incoming hC)
    (hw'.isFormNear_outgoing hC)
  obtain ⟨w, hw⟩ := hPp.exists_orientingForm (S := Sum.rec SK SK)
    (S' := Sum.rec noSymmetry noSymmetry) hα
    (Sum.rec (fun j => hw₀.isFormNear_incoming hD (.inr (.inl j)))
      fun j => hw₀.isFormNear_incoming hD (.inr (.inr j)))
      (Sum.rec (fun k => k.elim) fun k => k.elim)
  -- numbers
  obtain ⟨c₁, hc₁⟩ := Bordism.exists_isOrbitCount w₁ hc'.1 hc'.2.1
  obtain ⟨c₂, hc₂⟩ := Bordism.exists_isOrbitCount w₂ hc'.1 hc'.2.1
  have h3 : c₁ = c' := eq_of_sub_mem
    (hC.sub_mem_range_boundary h1 isOrientingForm_areaForm hw' hw₁ hc' hc₁)
    (Sum.rec hSK fun k => k.elim) (Sum.rec (fun k => k.elim) fun k => k.elim)
  have h4 : c₂ = c' := eq_of_sub_mem
    (hC.sub_mem_range_boundary h2 isOrientingForm_areaForm hw' hw₂ hc' hc₂)
    (Sum.rec hSK fun k => k.elim) (Sum.rec (fun k => k.elim) fun k => k.elim)
  have : Nonempty C₁.Space := by
    have h6 : (0, 0, Classical.arbitrary S) ∈ a₁.target :=
      h1.target_eq ▸ (norm_zero.trans_lt (exp_pos π) : ‖(0 : ℂ)‖ < exp π)
    exact ⟨a₁.symm (0, 0, Classical.arbitrary S)⟩
  have : Nonempty C₂.Space := by
    have h6 : (0, 0, Classical.arbitrary S) ∈ a₂.target :=
      h2.target_eq ▸ (norm_zero.trans_lt (exp_pos π) : ‖(0 : ℂ)‖ < exp π)
    exact ⟨a₂.symm (0, 0, Classical.arbitrary S)⟩
  have hr₀ : Function.Injective (r ∘ Sum.inr : η ⊕ η → ℕ) := hc₀.1.comp Sum.inr_injective
  have hε : ∀ k, Bordism.endSign η Empty k = 1 ∨ Bordism.endSign η Empty k = -1 :=
    Sum.rec (fun _ => .inr rfl) fun k => k.elim
  have hs (j k : η ⊕ Empty) (_ : Bordism.endSign η Empty j = Bordism.endSign η Empty k)
      (h : Sum.elim (fun i => s (.inl i)) (fun k => s' (.inl k)) j =
        Sum.elim (fun i => s (.inl i)) (fun k => s' (.inl k)) k) : j = k := by
    obtain (j | j) := j
    · obtain (k | k) := k
      · exact hc'.1 h
      · exact k.elim
    · exact j.elim
  obtain ⟨q, hq⟩ := LongNeck.exists_isFormDegree (η := Empty) (ε := Bordism.endSign η Empty)
    (ε' := Bordism.endSign η Empty)
    (r₁ := Sum.elim (fun k => s' (.inr k)) (Sum.elim (fun i => s (.inl i)) fun k => s' (.inl k)))
    (r₂ := Sum.elim (fun k => s (.inr k)) (Sum.elim (fun i => s (.inl i)) fun k => s' (.inl k)))
    (r := (Sum.elim (Sum.elim (fun i => r (.inr (.inl i))) fun k => r' (.inl k))
        (Sum.elim (fun i => r (.inr (.inr i))) fun k => r' (.inr k))))
    hε hε hs hs (fun j k _ h => by
      obtain (j | j) | (j | j) := j <;> obtain (k | k) | (k | k) := k <;>
        first
        | exact j.elim
        | exact k.elim
        | simpa using hr₀ h) (fun k => k.elim) (fun _ _ k => k.elim) fun _ _ k => k.elim
  have hts (o) (p) : p ∈ (tube (u o)).source := ⟨mem_univ _, hu.isPair.source_eq o ▸ mem_univ p.2⟩
  have hp1 : w₁.IsPullback w left :=
    Bordism.OrientingForm.IsFrom.isPullback (j := a₁.trans (tube (u false)))
    (fun x hx => (hw₁ x hx.1).trans (hu.isPulledBackAt false (a₁ x))) hw hα
    hP.agreesAlong_left.isPositive hPp.isPositive fun x _ =>
      ⟨⟨h1.source_eq.ge trivial, hts false _⟩, hPp.source_eq.ge trivial, hl x⟩
  have hp2 : w₂.IsPullback w right :=
    Bordism.OrientingForm.IsFrom.isPullback (j := a₂.trans (tube (u true)))
    (fun x hx => (hw₂ x hx.1).trans (hu.isPulledBackAt true (a₂ x))) hw hα
    hP.agreesAlong_right.isPositive hPp.isPositive fun x _ =>
      ⟨⟨h2.source_eq.ge trivial, hts true _⟩, hPp.source_eq.ge trivial, hr x⟩
  have key := hP.isOrbitCount (S₁ := SK) (S₂ := SK) (S₁' := noSymmetry) (S₂' := noSymmetry)
    (SK := noSymmetry) (SK' := noSymmetry) (a := w) (a₁ := w₁) (a₂ := w₂) hp1 hp2
    (fun U _ k => k.elim) (fun u _ => ⟨1, one_mem _, fun k => k.elim⟩) (r := r ∘ Sum.inr)
    (r' := r') hr₀ hc₀.2.1 (r₁ := s) (r₁' := s') (r₂ := s)
    (r₂' := s') (q := q) hq (n := c₁) (n' := c₂)
  have h5 := key hc₁ hc₂
  have h6 := hD.comp_sub_mem_range_boundary (e := (Equiv.emptySum Empty (η ⊕ η)).symm)
    (e' := .refl _) (r := r) (r' := r') hPp hα hw₀ hw h5 hc₀
    (p := fun s => Sum.rec isEmptyElim s) (fun _ _ => rfl) (q := fun t => t) fun _ _ => rfl
  have h7 := eq_of_sub_mem h6 (Sum.rec hSK hSK) (Sum.rec (fun k => k.elim)
    fun k => k.elim)
  refine (congrFun₂ h7 (Sum.rec κ κ) isEmptyElim).trans ?_
  have h8 (f : Empty → ZMod 2) : Sum.elim (fun j => (SK j).degree (κ j)) f = 0 :=
    funext (Sum.rec (fun j => congrFun (hK.degree_eq j) (κ j)) fun k => k.elim)
  have h9 {s t} (hs : ∀ j, s (.inl j) = κ j) : c' s t = c' (Sum.rec κ isEmptyElim) isEmptyElim :=
    congrArg₂ c' (funext (Sum.rec hs fun k => k.elim)) (funext (Sum.rec (fun k => k.elim)
      fun k => k.elim))
  rw [Fintype.sum_unique, h3, h4, h8, h8, Fintype.sum_empty, hq.apply_zero, ZMod.val_zero, pow_zero,
    one_mul, sq]
  exact congrArg₂ _ (h9 fun _ => rfl) (h9 fun _ => rfl)

theorem IsCollared.sub_mem_range_boundary (hu : IsCollared G F u SN y m α)
    (hK : IsRingSymmetry G SK k n) (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S)))
    (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (hb : far ≤ b)
    {L : Bordism (Sum.elim N noSlice) (Sum.elim N (Sum.elim K K))} {a V}
    (hL : L.IsPart F.cylinder {x | ∀ o p, tube (u o) p = x → exp π < ‖toPlane p‖}
      (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
      (Sum.rec (fun j p => (p.1 + b, y j p.2))
        (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)))
          fun j p => tube (u true) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2))))
      (Sum.rec (fun j p => m j p.2) fun i => i.elim)
      (Sum.rec (fun j p => m j p.2) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)) a V)
    {C : Bordism (Sum.elim K noSlice) (Sum.elim noSlice noSlice : Empty ⊕ Empty → FloerSlice)}
    {a' V'}
    (hC : C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < exp π}
      (Sum.rec (fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun i => i.elim)
      (Sum.rec (fun i => i.elim) fun i => i.elim) a' V')
    {w : L.OrientingForm (Sum.rec SN noSymmetry) (Sum.rec SN (Sum.rec SK SK))}
    {w' : C.OrientingForm (Sum.rec SK noSymmetry) (Sum.rec noSymmetry noSymmetry)}
    (hw : w.IsFrom T.cylinder a α)
    (hw' : w'.IsFrom TS.cylinder.cylinder a' fun _ => areaForm) (hσ : ∀ j e, ρ j < σ e) {c s s' c'}
    (hc : L.IsOrbitCount (Sum.elim ρ isEmptyElim) (Sum.elim ρ σ) w c)
    (hc' : C.IsOrbitCount s s' w' c') (κ : ∀ j, (SK j).Orbit) :
    (fun s t => c (Sum.rec s isEmptyElim) (Sum.rec t (Sum.rec κ κ)) *
        c' (Sum.rec κ isEmptyElim) isEmptyElim ^ 2 : OrbitEntries SN SN) -
      (fun s t => if s = t then 1 else 0) ∈ (OrbitEntries.boundary ρ ρ).range := by
  have (j : ι) : Nonempty (SliceType.datum (N j)).Slice := inferInstanceAs (Nonempty (N j).Space)
  have (j : η) : Nonempty (SliceType.datum (K j)).Slice := inferInstanceAs (Nonempty (K j).Space)
  obtain ⟨⟨j₀, x₀⟩, -⟩ := hu.isDivision.bijective.2 (u true (0, Classical.arbitrary S))
  have : Nonempty ι := ⟨j₀⟩
  have : Nonempty Y := ⟨y j₀ x₀⟩
  obtain ⟨X, L', D, d, d', a₀, a₁, a₂, V₀, V₁, V₂, hX, hXp, hLp, hDp⟩ :=
    exists_capsCut hu.isDivision.hasIndexStep hu.isDivision hu.isPair hu.agreesAlong hK.isRing hb
  -- two-forms on the parts
  have hα := hu.isOrientingForm
  obtain ⟨w₁, hw₁⟩ := hLp.exists_orientingForm (S := Sum.rec SN noSymmetry)
    (S' := Sum.rec SN (Sum.rec SK SK)) hα (hw.isFormNear_incoming hL) (hw.isFormNear_outgoing hL)
  obtain ⟨w₀, hw₀⟩ := hXp.exists_orientingForm (S := Sum.rec SN noSymmetry)
    (S' := Sum.rec SN noSymmetry) hα
    (Sum.rec (fun j => hw.isFormNear_incoming hL (.inl j)) fun k => k.elim)
    (Sum.rec (fun j => hw.isFormNear_outgoing hL (.inl j)) fun k => k.elim)
  have hform (o : Bool) (j : η) (p : ℝ × (K j).Space) (hp : p.1 < -0) :
      (SK j).IsFormNear T.cylinder
        (fun p => tube (u o) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2))) α p := by
    refine hu.isFormNear_tube (hK.isFormNear_of_eq hS (.of_forall fun _ => rfl)) ?_ o
    have h3 := (hK.isRing.isCoveredAt_polar false j (((1 - p.1)⁻¹ - 1) / 2, p.2)).continuousAt
    refine h3.comp (f := fun p : ℝ × (K j).Space => (((1 - p.1)⁻¹ - 1) / 2, p.2)) ?_
    have h2 : 1 - p.1 ≠ 0 := by linarith
    fun_prop (disch := exact h2)
  obtain ⟨w₂, hw₂⟩ := hDp.exists_orientingForm (S := Sum.rec noSymmetry (Sum.rec SK SK))
    (S' := Sum.rec noSymmetry noSymmetry) hα
    (Sum.rec (fun k => k.elim) (Sum.rec (fun j => ⟨0, hform false j⟩) fun j => ⟨0, hform true j⟩))
    (Sum.rec (fun k => k.elim) fun k => k.elim)
  -- their numbers
  obtain ⟨c₁, hc₁⟩ := Bordism.exists_isOrbitCount w₁ hc.1 hc.2.1
  have hσ' : Function.Injective (Sum.elim isEmptyElim σ : Empty ⊕ (η ⊕ η) → ℕ) :=
    (Function.injective_of_subsingleton _).sumElim
      (fun i j hij => Sum.inr_injective (hc.2.1 hij)) fun k => k.elim
  obtain ⟨c₂, hc₂⟩ := Bordism.exists_isOrbitCount (r' := isEmptyElim) w₂ hσ'
    (Function.injective_of_subsingleton _)
  have : Nonempty L'.Space := ⟨L'.incoming (.inl j₀) (0, x₀)⟩
  have : Nonempty D.Space := by
    have h2 : tube (u true) (0, 0, Classical.arbitrary S) ∈ a₂.target :=
      hDp.target_eq ▸ mem_iUnion.2 ⟨true, _,
        (norm_zero.trans_lt (exp_pos π) : ‖(0 : ℂ)‖ < exp π), rfl⟩
    exact ⟨a₂.symm (tube (u true) (0, 0, Classical.arbitrary S))⟩
  have (e : η ⊕ η) : Subsingleton ((Sum.rec SK SK : ∀ e, (Sum.elim K K e).Symmetry) e).Orbit :=
    Sum.rec hK.subsingleton hK.subsingleton e
  have hXa (z : ℝ × Y) : z ∈ a₀.target := hXp.target_eq.ge trivial
  -- the automorphisms of the cylinder keep the lines which avoid the copies of `S`
  have hO : IsOpen {x | ∀ o s, u o (0, s) ≠ x} := by
    have h2 (o : Bool) : IsClosed (range fun s => u o (0, s)) :=
      (isCompact_range ((continuousOn_univ.1 (hu.isPair.source_eq o ▸ (u o).continuousOn)).comp
        (.prodMk_right 0))).isClosed
    convert (isClosed_iUnion_of_finite h2).isOpen_compl using 1
    ext x
    simp
  have hneck {U} (hU : U ∈ X.symmetries (Sum.rec SN noSymmetry) (Sum.rec SN noSymmetry)) (o : Bool)
      {j : η} {c e e'} (hc : X.IsNeck (K := K j) (a₁.trans a₀.symm) (a₂.trans a₀.symm) e e' c)
      (he : ∀ p, 1 < p.1 → a₁ (e p) = tube (u o) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)))
      {t : ℝ} (ht : |t| < 1) : (fun x => U (c (t, x))) ∈ (SK j).group := by
    refine (hK.group_eq j).ge (Bordism.IsPart.slice_mem_innerOver (i := .refl (ℝ × Y))
      (.refl F.cylinder.toMetricBundle) hu.isDivision hO (subset_univ _) hXp
      (fun j => (hu.group_eq j).le) hU hc.source_eq hc.agreesAlong (s := -(1 / 4))
      (by norm_num [abs_div]) (fun x hx => ?_) ht)
    refine ⟨_, ⟨trivial, fun o' s h2 => ?_⟩, .symm
      ((congrArg a₀ (hc.apply_neg (1 / 4) x (by norm_num) (by norm_num))).trans
        ((a₀.right_inv (hXa _)).trans (he (1 / (1 / 4) - 1, x) (by norm_num))))⟩
    have h3 : 0 = (-(toPlane (ring (k j) _))⁻¹).re :=
      congrArg Prod.fst (hu.isPair.apply_eq_iff.1 h2).2
    rw [Complex.neg_re, Complex.inv_re, zero_eq_neg, div_eq_zero_iff, Complex.normSq_eq_zero,
      or_iff_left toPlane_ring_ne_zero, toPlane_ring, Complex.re_ofReal_mul] at h3
    exact hx ((mul_eq_zero.1 h3).resolve_left (exp_pos _).ne')
  have key := hX.isOrbitCount_of_subsingleton (S := SN) (S' := SN) (SK := Sum.rec SK SK) (a := w₀)
    (a₁ := w₁) (a₂ := w₂)
    (hw₁.isPullback hw₀ hα hX.agreesAlong_left.isPositive hXp.isPositive fun x hx =>
      ⟨hx.1, hXp.source_eq.ge trivial, a₀.right_inv hx.2⟩)
    (hw₂.isPullback hw₀ hα hX.agreesAlong_right.isPositive hXp.isPositive fun x hx =>
      ⟨hx.1, hXp.source_eq.ge trivial, a₀.right_inv hx.2⟩)
    (fun U hU => Sum.rec
      (fun j => ⟨1, one_pos, fun t => hneck hU false (hX.isNeck (.inl j))
        (hLp.outgoing (.inr (.inl j)))⟩)
      fun j => ⟨1, one_pos, fun t => hneck hU true (hX.isNeck (.inr j))
        (hLp.outgoing (.inr (.inr j)))⟩)
    (fun g hg => exists_symmetry_tubes hu.isPair hu.agreesAlong hu.isDivision hK.isRing hξ h1 hLp
      hu.group_eq hu.group_eq hK.group_eq hK.group_eq hg)
    (Sum.rec hK.degree_eq hK.degree_eq) (r := Sum.elim ρ isEmptyElim)
    (r' := Sum.elim ρ isEmptyElim) (r₁' := Sum.elim ρ σ) (r₂ := Sum.elim isEmptyElim σ)
    (r₂' := isEmptyElim) hc.1 hc.1 (fun _ _ => .rfl) (fun _ _ => .rfl) hσ (n := c₁) (n' := c₂)
  have h2 := key hc₁ hc₂ (Sum.rec κ κ)
  -- the numbers on the cylinder
  let w₀' : (X.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.sumEmpty ι Empty).symm).OrientingForm
      SN SN := ⟨w₀.toFun, w₀.isOrientingForm, fun i => w₀.exists_incoming (.inl i),
        fun k => w₀.exists_outgoing (.inl k)⟩
  have hρ : Function.Injective ρ := fun i j hij => Sum.inl_injective (hc.1 hij)
  obtain ⟨c₀, hc₀⟩ := Bordism.exists_isOrbitCount w₀' hρ hρ
  have hXr := hXp.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.sumEmpty ι Empty).symm
  have h3 := hu.isDivision.sub_mem_range_boundary hα hu.isFormNear ((exp_pos _).le.trans hb)
    hXr hw₀ hc₀
  have h4 := hXp.comp_sub_mem_range_boundary (e := (Equiv.sumEmpty ι Empty).symm)
    (e' := (Equiv.sumEmpty ι Empty).symm) (r := Sum.elim ρ isEmptyElim)
    (r' := Sum.elim ρ isEmptyElim) hXr hα hw₀ hw₀ (w' := w₀') hc₀ h2
    (p := fun s => Sum.rec s isEmptyElim) (fun _ _ => rfl) (q := fun t => Sum.rec t isEmptyElim)
    fun _ _ => rfl
  -- the complement of the tubes
  have h5 := OrbitEntries.comp_mem_range_boundary (e := Sum.inl) (e' := Sum.inl) Sum.inl_injective
    Sum.inl_injective (Sum.rec (fun j hj => (hj ⟨j, rfl⟩).elim) fun k => k.elim)
    (Sum.rec (fun j hj => (hj ⟨j, rfl⟩).elim) (Sum.rec
      (fun j _ => ⟨(SK j).differential_eq_zero (hK.degree_eq j), hK.degree_eq j⟩)
      fun j _ => ⟨(SK j).differential_eq_zero (hK.degree_eq j), hK.degree_eq j⟩))
    (p := fun s => Sum.rec s isEmptyElim) (fun _ _ => rfl)
    (fun s i y => Sum.rec_update_left (γ := fun e => ((Sum.rec SN noSymmetry :
      ∀ e, (Sum.elim N noSlice e).Symmetry) e).Orbit) s isEmptyElim i y)
    (q := fun t => Sum.rec t (Sum.rec κ κ)) (fun _ _ => rfl)
    (fun s i y => Sum.rec_update_left (γ := fun e => ((Sum.rec SN (Sum.rec SK SK) :
      ∀ e, (Sum.elim N (Sum.elim K K) e).Symmetry) e).Orbit) s (Sum.rec κ κ) i y)
    (hLp.sub_mem_range_boundary hL hα hw₁ hw hc₁ hc)
  have h6 := count_caps hu hK hDp hw₂ hc₂ hC hw' hc' κ
  have h7 := add_mem (add_mem (zsmul_mem h5 (c' (Sum.rec κ isEmptyElim) isEmptyElim ^ 2)) h4) h3
  refine (congrArg (· ∈ (OrbitEntries.boundary ρ ρ).range) (funext₂ fun s t => ?_)).mp h7
  have h8 (p q r w z d : ℤ) (hz : w = z ^ 2) :
      z ^ 2 * (p - q) + (q * w - r) + (r - d) = p * z ^ 2 - d := by
    rw [hz]
    ring
  exact h8 _ _ _ _ _ _ h6

end FurtherProofs.Orbifold.Join
