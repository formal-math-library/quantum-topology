/-
Borders which have the same sign.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveValues

/-!
# Borders with the same sign

A border without unknowns which is positive on given solutions has the sign of these solutions.  So
has a border with one unknown, if its vector is given up to a positive factor and the values of the
map.  The borders of maps which are moved along a line keep their signs: the sign which a half of
the motion gives appears twice.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.eq_of_isPositiveOn`: no unknowns.
* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.eq_of_isPositiveOn_of_sub`: one unknown.
* `FurtherProofs.InstantonKnot.WeakSpaces.RealisesFamily.eq_of_isPositiveOn`: moved maps.
* `FurtherProofs.InstantonKnot.AreLineSigns.eq_of_isPositiveOn`: operators over a cylinder.
-/

open Set Module Filter Topology MeasureTheory Manifold UniformSpace
open SingularInstanton (Border)
open FarTopology.InstantonClosed (BorderEquiv)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP
open MonopoleKnot (HasPositiveValues)

section Operators

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Operators which differ in their last components have the relative sign `1` if these are positive
on the same solutions. -/
private theorem relSign_eq_one_of_det_pos {k : ℕ} {S S' : G →L[ℝ] F × (Fin k → ℝ)}
    (hS : S.IsInvertible) (hS' : S'.IsInvertible) (h1 : ∀ x, (S' x).1 = (S x).1) {z : Fin k → G}
    (hz : ∀ j, (S (z j)).1 = 0) (h : 0 < (Matrix.of fun i j => (S (z j)).2 i).det)
    (h' : 0 < (Matrix.of fun i j => (S' (z j)).2 i).det) : relSign S S' = 1 := by
  let C : (Fin k → ℝ) →L[ℝ] Fin k → ℝ :=
    .snd ℝ F (Fin k → ℝ) ∘L S' ∘L S.inverse ∘L .inr ℝ F (Fin k → ℝ)
  have hC : ∀ x y, S x = (0, y) → (S' x).2 = C y := fun x y hx => by
    change _ = (S' (S.inverse (0, y))).2
    rw [← hx, hS.inverse_apply_self]
  have h2 : (Matrix.of fun i j => (S' (z j)).2 i) =
      LinearMap.toMatrix' (C : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) *
        Matrix.of fun i j => (S (z j)).2 i := by
    ext i j
    exact (congrFun (hC (z j) _ (Prod.ext (hz j) rfl)) i).trans
      (congrFun (LinearMap.toMatrix'_mulVec (C : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) _) i).symm
  rw [h2, Matrix.det_mul, LinearMap.det_toMatrix'] at h'
  have h3 : 0 < C.det := (pos_iff_pos_of_mul_pos h').2 h
  rw [WeakSpaces.relSign_eq_sign_det hS hS' h1 hC, sign_pos h3]
  rfl

/-- Operators which differ by an operator of rank one. -/
private theorem isInvertible_add_smulRight {S : G →L[ℝ] F} (hS : S.IsInvertible) {φ : G →L[ℝ] ℝ}
    {x : G} (h : 1 + φ x ≠ 0) : (S + φ.smulRight (S x)).IsInvertible := by
  have h1 : S + φ.smulRight (S x) = S ∘L (.id ℝ G + φ.smulRight x) := by
    ext y
    simp
  rw [h1]
  refine hS.comp ⟨.equivOfInverse (.id ℝ G + φ.smulRight x)
    (.id ℝ G - (1 + φ x)⁻¹ • φ.smulRight x) (fun y => ?_) fun y => ?_, rfl⟩
  · have h2 : (1 + φ x)⁻¹ * (φ y + φ y * φ x) = φ y := by
      field_simp
    simp [smul_smul, h2]
  · have h2 : (1 + φ x)⁻¹ * φ y * φ x = φ y - (1 + φ x)⁻¹ * φ y := by
      field_simp
      ring
    simp [smul_smul, h2]

end Operators

namespace WeakSpaces

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} {W : WeakSpaces U E F}
  {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}

section

variable {D : X → X} {L : E →L[ℝ] F} {f g : Border X X} {s s' : ℤ} {k : ℕ} {v : Fin k → U}

/-- The last components of an operator which reads a border are positive where the border is. -/
private theorem Reads.det_pos {m : ℕ} {ψ : Fin m → X} {Q : X → Fin k → ℝ}
    {M : Matrix (Fin k) (Fin m) ℝ} {R : E × (Fin m → ℝ) →L[ℝ] F × (Fin k → ℝ)}
    (hR : W.Reads L ψ Q M R) {x : Fin k → E} (hx : ∀ j, W.incl (x j) = W.value (v j))
    (hx0 : ∀ j, (R (x j, 0)).1 = 0) (h : 0 < (Matrix.of fun i j => Q (v j) i).det) :
    0 < (Matrix.of fun i j => (R (x j, 0)).2 i).det := by
  obtain ⟨A, hA, hA'⟩ := hR.exists_lastMap
  have h1 : (Matrix.of fun i j => Q (v j) i) =
      LinearMap.toMatrix' (A : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) *
        Matrix.of fun i j => (R (x j, 0)).2 i := by
    ext i j
    have h2 := hA' (x j, 0) (v j) _ (hx j) (Prod.ext (hx0 j) rfl)
    rw [Matrix.mulVec_zero, add_zero] at h2
    exact (congrFun h2 i).trans
      (congrFun (LinearMap.toMatrix'_mulVec (A : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) _) i).symm
  rw [h1, Matrix.det_mul, LinearMap.det_toMatrix'] at h
  exact (pos_iff_pos_of_mul_pos h).1 hA

variable (h : W.Realises D L) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) (hf : W.HasSign L σ f s)
  (hg : W.HasSign L σ g s') (hv : ∀ j, D (v j) = 0) (hfv : HasPositiveValues f fun j => (v j : X))
  (hgv : HasPositiveValues g fun j => (v j : X))
include h hσ hL hf hg hv hfv hgv

/-- **Borders without unknowns** which are positive on the same solutions have the same sign. -/
theorem HasSign.eq_of_isPositiveOn (hfm : f.m = 0) (hgm : g.m = 0) : s = s' := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  obtain ⟨hn, hfv⟩ := hfv
  obtain ⟨hn', hgv⟩ := hgv
  obtain rfl : m = 0 := hfm
  obtain rfl : m' = 0 := hgm
  obtain rfl : n = k := hn
  obtain rfl : n' = n := hn'
  obtain ⟨R, hR, rfl⟩ := hf
  obtain ⟨R', hR', rfl⟩ := hg
  choose x hx hx' using fun j => h.exists_weak (v j) 0 (hv j)
  have hfst (y : E × (Fin 0 → ℝ)) : (R y).1 = L y.1 := (hR.fst_eq y.1 y.2).trans (by simp)
  have hfst' (y : E × (Fin 0 → ℝ)) : (R' y).1 = L y.1 := (hR'.fst_eq y.1 y.2).trans (by simp)
  have h0 (j) : (R (x j, 0)).1 = 0 := (hfst _).trans ((hx' j).trans (map_zero _))
  have h1 : relSign R R' = 1 := relSign_eq_one_of_det_pos hR.isInvertible hR'.isInvertible
    (fun y => (hfst' y).trans (hfst y).symm) h0 (hR.det_pos hx h0 hfv)
      (hR'.det_pos hx (fun j => (hfst' _).trans ((hfst _).symm.trans (h0 j))) hgv)
  have h2 := hσ.mul_eq_sign (hR.toHasVectors.corner_eq ▸ hL) (hR'.toHasVectors.corner_eq ▸ hL)
    hR.isInvertible hR'.isInvertible
  rw [sign_eq_relSign hR.isInvertible hR'.isInvertible
    (hR.toHasVectors.sub_mem hR'.toHasVectors), h1] at h2
  have h3 := hσ.mul_self (hR.toHasVectors.corner_eq ▸ hL) hR.isInvertible
  linear_combination σ R' * h3 - σ R * h2

/-- **Borders with one unknown** which are positive on the same solutions have the same sign, if
their vectors are positive multiples of each other up to the values of the map. -/
theorem HasSign.eq_of_isPositiveOn_of_sub (hfm : f.m = 1) (hgm : g.m = 1)
    (hψ : ∀ i j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ U, D u = g.ψ j - r • f.ψ i) : s = s' := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  obtain ⟨hn, hfv⟩ := hfv
  obtain ⟨hn', hgv⟩ := hgv
  obtain rfl : m = 1 := hfm
  obtain rfl : m' = 1 := hgm
  obtain rfl : n = k := hn
  obtain rfl : n' = n := hn'
  obtain ⟨R, hR, rfl⟩ : ∃ R : E × (Fin 1 → ℝ) →L[ℝ] F × (Fin n' → ℝ),
    W.Reads L ψ Q M R ∧ σ R = s := hf
  obtain ⟨R', hR', rfl⟩ : ∃ R : E × (Fin 1 → ℝ) →L[ℝ] F × (Fin n' → ℝ),
    W.Reads L ψ' Q' M' R ∧ σ R = s' := hg
  choose x hx hx' using fun j => h.exists_weak (v j) 0 (hv j)
  -- the difference of the vectors is a value of the first operator
  set δ : U := ⟨ψ' 0, hR'.mem 0⟩ - ⟨ψ 0, hR.mem 0⟩ with hδ
  obtain ⟨r, hr, u, hu, hu'⟩ := hψ 0 0
  obtain ⟨y, -, hy⟩ := h.exists_weak ⟨u, hu⟩ (⟨ψ' 0, hR'.mem 0⟩ - r • ⟨ψ 0, hR.mem 0⟩) hu'
  let z : E × (Fin 1 → ℝ) := (y, fun _ => r - 1)
  have hz : (R z).1 = W.value δ := by
    rw [hR.fst_eq, hy, hδ]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_sub, map_smul]
    module
  have h5 : 0 < 1 + z.2 0 := by simpa [z] using hr
  let φ : E × (Fin 1 → ℝ) →L[ℝ] ℝ := .proj 0 ∘L .snd ℝ E (Fin 1 → ℝ)
  set R₁ := R + φ.smulRight (R z) with hR₁
  have i₁ : R₁.IsInvertible := isInvertible_add_smulRight hR.isInvertible (φ := φ) h5.ne'
  have v₁ : W.HasVectors L ψ' R₁ := ⟨hR'.mem, fun x p => by
    have h6 : R₁ (x, p) = R (x, p) + p 0 • R z := rfl
    rw [h6, Prod.fst_add, Prod.smul_fst, hz, hR.fst_eq]
    simp [hδ, smul_sub]⟩
  have h6 : relSign R R₁ = 1 := by
    rw [hR₁, relSign_add_smulRight hR.isInvertible i₁, hR.isInvertible.inverse_apply_self]
    exact congrArg _ (sign_pos h5)
  have h7 (j) : R₁ (x j, 0) = R (x j, 0) := by simp [hR₁, φ]
  have h0 (j) : (R (x j, 0)).1 = 0 := (hR.fst_eq _ _).trans (by simp [hx' j])
  have h1 : relSign R₁ R' = 1 := relSign_eq_one_of_det_pos i₁ hR'.isInvertible
    (fun y => (hR'.fst_eq y.1 y.2).trans (v₁.fst_eq y.1 y.2).symm) (z := fun j => (x j, 0))
    (fun j => (congrArg Prod.fst (h7 j)).trans (h0 j)) (by
      simp only [h7]
      exact hR.det_pos hx h0 hfv)
    (hR'.det_pos hx (fun j => (hR'.fst_eq _ _).trans (by simp [hx' j])) hgv)
  have h2 := hσ.mul_eq_sign (hR.toHasVectors.corner_eq ▸ hL) (hR'.toHasVectors.corner_eq ▸ hL)
    hR.isInvertible hR'.isInvertible
  rw [sign_eq_relSign hR.isInvertible hR'.isInvertible (hR.toHasVectors.sub_mem hR'.toHasVectors),
    ← relSign_mul_relSign hR.isInvertible i₁ hR'.isInvertible (hR.toHasVectors.sub_mem v₁)
      (v₁.sub_mem hR'.toHasVectors), h6, h1, one_mul] at h2
  have h3 := hσ.mul_self (hR.toHasVectors.corner_eq ▸ hL) hR.isInvertible
  linear_combination σ R' * h3 - σ R * h2

end

/-- **Borders of maps which are moved along a line** keep their signs. -/
theorem RealisesFamily.eq_of_hasSign_push [CompleteSpace E] [CompleteSpace F] {Q₀ : Set (X → ℝ)}
    {D : ℝ → X → X} {L : ℝ → E →L[ℝ] F} {f : Border X X} {s s' : ℤ}
    (h : ∀ a b : ℝ, W.RealisesFamily Q₀ (Icc 0 1) (fun x => D (a + b * x)) fun x => L (a + b * x))
    (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hL : ∀ t, L t ∈ 𝒟) (C : BorderEquiv (U : Set X) (U : Set X) Q₀ (U : Set X) (U : Set X) Q₀)
    {c : ℝ} (hC : ∀ t u, D t (C.unknown u) = C.rhs (D (t + c) u)) {t : ℝ}
    (hf : f.IsFraming (D (t + c + c)) U U Q₀) (hs : W.HasSign (L (t + c + c)) σ f s)
    (hs' : W.HasSign (L t) σ (C.push (C.push f)) s') : s = s' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf1 : (C.push f).IsFraming (D (t + c)) U U Q₀ := (C.isFraming_push_iff (hC (t + c)) f).2 hf
  have hf2 : (C.push (C.push f)).IsFraming (D t) U U Q₀ := (C.isFraming_push_iff (hC t) _).2 hf1
  obtain ⟨r, hr⟩ := ((h (t + c) 0).realises 0 h0).exists_hasSign ((h (t + c) 0).isFredholm 0 h0)
    (by simpa using hf1) σ
  rw [zero_mul, add_zero] at hr
  have h1 := ((h (t + c + c) (-c)).transportSign_iff_of_hasSign h𝒟 hσ (fun _ _ => hL _) hsep hf.2.1
    hf1.2.1 (s := s * r) (by simpa using hs) (by simpa using hr)).2 rfl
  have h2 := C.transportSign_push (fun v hv w hw => U.sub_mem hv hw) U.zero_mem
    (D' := fun x => D (t + c + -c * x)) (fun x u => (hC _ u).trans (by ring_nf)) h1
  have h3 := ((h (t + c) (-c)).transportSign_iff_of_hasSign h𝒟 hσ (fun _ _ => hL _) hsep hf1.2.1
    hf2.2.1 (by simpa using hr) (by simpa using hs')).1 h2
  have h4 := hr.mul_self hσ (hL _)
  linear_combination r * h3 - (s - s') * h4

/-- **Borders of moved maps** have the same sign if they are positive on the same solutions, up to
the motion, and have at most one unknown, whose vector is given up to the motion, a positive factor
and the values of the map. -/
theorem RealisesFamily.eq_of_isPositiveOn [CompleteSpace E] [CompleteSpace F] {Q₀ : Set (X → ℝ)}
    {D : ℝ → X → X} {L : ℝ → E →L[ℝ] F} {f g : Border X X} {s s' : ℤ}
    (h : ∀ a b : ℝ, W.RealisesFamily Q₀ (Icc 0 1) (fun x => D (a + b * x)) fun x => L (a + b * x))
    (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hL : ∀ t, L t ∈ 𝒟)
    {C : ℝ → BorderEquiv (U : Set X) (U : Set X) Q₀ (U : Set X) (U : Set X) Q₀}
    (hC : ∀ c t u, D t ((C c).unknown u) = (C c).rhs (D (t + c) u)) {a b : ℝ}
    (hf : f.IsFraming (D a) U U Q₀) (hs : W.HasSign (L a) σ f s) (hs' : W.HasSign (L b) σ g s')
    {k : ℕ} {v : Fin k → U} (hv : ∀ j, D b (v j) = 0) (hgv : HasPositiveValues g fun j => (v j : X))
    (hfv : HasPositiveValues f fun j =>
      (C ((a - b) / 2)).unknown.symm ((C ((a - b) / 2)).unknown.symm (v j : X)))
    (hm : f.m = g.m) (hm1 : f.m ≤ 1) (hψ : ∀ i j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ U,
      D b u = g.ψ j - r • (C ((a - b) / 2)).rhs ((C ((a - b) / 2)).rhs (f.ψ i))) : s = s' := by
  let A := C ((a - b) / 2)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha : b + (a - b) / 2 + (a - b) / 2 = a := by ring
  have h1 : (A.push (A.push f)).IsFraming (D b) U U Q₀ :=
    (A.isFraming_push_iff (hC _ b) _).2 ((A.isFraming_push_iff (hC _ _) f).2 (ha.symm ▸ hf))
  have h2 := (h b 0).realises 0 h0
  rw [zero_mul, add_zero] at h2
  have h3 := (h b 0).isFredholm 0 h0
  rw [zero_mul, add_zero] at h3
  obtain ⟨r, hr⟩ := h2.exists_hasSign h3 h1 σ
  have h4 : s = r := RealisesFamily.eq_of_hasSign_push h h𝒟 hσ hsep hL A (hC _) (ha.symm ▸ hf)
    (ha.symm ▸ hs) hr
  rw [h4]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm1 with hm0 | hm0
  · exact hr.eq_of_isPositiveOn h2 hσ (hL b) hs' hv hfv hgv hm0 (hm.symm.trans hm0)
  · exact hr.eq_of_isPositiveOn_of_sub h2 hσ (hL b) hs' hv hfv hgv hm0 (hm.symm.trans hm0) hψ

end WeakSpaces

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {γ : Fin (n + 1) → V →L[ℝ] V} {𝓛 : Type*}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {W : WeakSpaces U F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)} {Q₀ : Set (X → ℝ)}
  {D : EReal → X → X} {f g : Border X X} {r r' : ℤ}

/-- **Borders of translates** over a cylinder. -/
theorem AreLineSigns.eq_of_isPositiveOn
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (hs : Ψ.sign = -1)
    {x y : 𝓛} (hx : β x = B (⊤, ⊥)) (hy : β y = B (⊤, ⊤))
    (h : ∀ {r : ℝ → ℝ}, Continuous r → W.RealisesFamily Q₀ (Icc 0 1) (fun x => D (r x))
      fun x => diagonalOperator γ B ⊤ (r x)) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    {C : ℝ → BorderEquiv (U : Set X) (U : Set X) Q₀ (U : Set X) (U : Set X) Q₀}
    (hC : ∀ (c t : ℝ) u, D t ((C c).unknown u) = (C c).rhs (D ((t + c : ℝ) : EReal) u)) {a b : ℝ}
    (hf : f.IsFraming (D a) U U Q₀) (hr : W.HasSign (diagonalOperator γ B ⊤ a) (σ y x) f r)
    (hr' : W.HasSign (diagonalOperator γ B ⊤ b) (σ y x) g r') {k : ℕ} {v : Fin k → U}
    (hv : ∀ j, D b (v j) = 0) (hgv : HasPositiveValues g fun j => (v j : X))
    (hfv : HasPositiveValues f fun j =>
      (C ((a - b) / 2)).unknown.symm ((C ((a - b) / 2)).unknown.symm (v j : X)))
    (hm : f.m = g.m) (hm1 : f.m ≤ 1) (hψ : ∀ i j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ U,
      D b u = g.ψ j - r • (C ((a - b) / 2)).rhs ((C ((a - b) / 2)).rhs (f.ψ i))) : r = r' := by
  have h1 (t : ℝ) : diagonalOperator γ B ⊤ t ∈
      F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β y) (β x) := by
    rw [hx, hy]
    exact diagonalOperator_mem hs (tendsto_const_nhds.congr fun r => (EReal.coe_add_top r).symm)
      (tendsto_coe_add_atTop (EReal.coe_ne_bot t))
        (tendsto_const_nhds.congr fun r => (EReal.coe_add_top r).symm)
          (tendsto_coe_add_atBot (EReal.coe_ne_top t))
  exact WeakSpaces.RealisesFamily.eq_of_isPositiveOn (D := fun t : ℝ => D t)
    (fun a b => h (r := fun x => a + b * x) (by fun_prop))
      (MetricBundle.isOperatorClass_lineOperators F.isIdentification_translate (hσ.isInvertible y)
        (hσ.isInvertible x)) (hσ.orients y x) hsep h1 hC hf hr hr' hv hgv hfv hm hm1 hψ

end Lines

end FurtherProofs.InstantonKnot
