/-
Isomorphisms of sections respect the cuts of ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses

/-!
# Isomorphisms of sections and cuts

Isomorphisms of two manifolds and automorphisms of the fibres of a bundle carry sections along.
They respect the cuts of an end far out if they do not depend on the time there.

## Main definition

* `FurtherProofs.InstantonKnot.IsCarriedAlong a b φ A B`: the isomorphisms `a` and `b` carry
  sections along the map `φ`, and the fibres by `A` and `B`.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isCarried_pieces`: **the cuts of necks**.
* `FurtherProofs.InstantonKnot.IsEndSystem.eventually_isCarried_along`,
  `FurtherProofs.InstantonKnot.IsEndSystem.eventually_isCarried`: the cuts of an end.
* `FurtherProofs.InstantonKnot.MetricFrame.End.isCarried_laterPieces_along`,
  `FurtherProofs.InstantonKnot.MetricFrame.End.isCarried_laterPieces`: the cuts of a cylinder.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory Function
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {E₁' : Type*} [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] {H₁' : Type*} [TopologicalSpace H₁']
  {V V₁ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V₁]
  [InnerProductSpace ℝ V₁] {W W₁ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]

section Neck

variable {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {I₁' : ModelWithCorners ℝ E₁' H₁'} {L₁ : Type*} [TopologicalSpace L₁]
  [ChartedSpace H₁' L₁] [IsManifold I₁' ∞ L₁] {T : MetricFrame I M n} {T₁ : MetricFrame I₁ M₁ n}
  {T' : MetricFrame I' L n} {T₁' : MetricFrame I₁' L₁ n} {φ : M₁ → M} {A : M₁ → V →L[ℝ] V₁}
  {B : M₁ → W →L[ℝ] W₁} {φ' : L₁ → L} {A' : L₁ → V →L[ℝ] V₁} {B' : L₁ → W →L[ℝ] W₁}
  {j : OpenPartialHomeomorph L M} {j₁ : OpenPartialHomeomorph L₁ M₁} {δ δ₁ : ℝ} {χ : L → ℝ}
  {ψ : M → ℝ} {χ₁ : L₁ → ℝ} {ψ₁ : M₁ → ℝ}

/-- Where a cut-off lives, the points of both manifolds correspond to those of their halves. -/
private theorem symm_eq {h : T'.IsSharedCutoff T j δ χ ψ} {h₁ : T₁'.IsSharedCutoff T₁ j₁ δ₁ χ₁ ψ₁}
    (hχ : ∀ x, χ₁ x = χ (φ' x))
    (hφ : ∀ x, χ₁ x ≠ 0 → φ (j₁ x) = j (φ' x) ∧ A (j₁ x) = A' x ∧ B (j₁ x) = B' x) {y : M₁}
    (hy : ψ₁ y ≠ 0) : ψ₁ y = ψ (φ y) ∧ φ' (j₁.symm y) = j.symm (φ y) ∧ A' (j₁.symm y) = A y ∧
      B' (j₁.symm y) = B y := by
  have h2 : y ∈ j₁.target := not_imp_comm.1 h₁.symm.eq_zero hy
  have h3 := h₁.apply_eq _ (j₁.map_target h2)
  rw [j₁.right_inv h2] at h3
  have h4 := hφ _ (h3 ▸ hy)
  rw [j₁.right_inv h2] at h4
  have h5 : φ' (j₁.symm y) ∈ j.source := not_imp_comm.1 h.eq_zero (hχ _ ▸ h3 ▸ hy)
  rw [h4.1, h.apply_eq _ h5, j.left_inv h5]
  exact ⟨h3.trans (hχ _), rfl, h4.2.1.symm, h4.2.2.symm⟩

private theorem eq_of_ne_zero {a b a₁ b₁ : ℝ} (h : a ^ 2 + b ^ 2 = 1) (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1)
    (ha : a₁ ≠ 0 → a₁ = a) (hb : b₁ ≠ 0 → b₁ = b) : a₁ = a := by
  by_contra h2
  obtain rfl : a₁ = 0 := not_imp_comm.1 ha h2
  have h3 : b₁ ≠ 0 := by
    rintro rfl
    norm_num at h₁
  rw [← hb h3, ← h₁, add_left_inj] at h
  exact h2 (sq_eq_sq_iff_eq_or_eq_neg.1 h |>.elim Eq.symm fun h => by rw [h, neg_zero])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M₁]
  [BorelSpace M₁] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V₁] {F : MetricBundle T V}
  {F₁ : MetricBundle T₁ V₁}

/-- The isomorphisms `a` of the jets and `b` of the values carry sections along the map `φ`, and the
fibres by the maps `A` and `B`. -/
structure IsCarriedAlong (a : F.jets ≃L[ℝ] F₁.jets)
    (b : Lp W 2 T.volume ≃L[ℝ] Lp W₁ 2 T₁.volume) (φ : M₁ → M) (A : M₁ → V →L[ℝ] V₁)
    (B : M₁ → W →L[ℝ] W₁) : Prop where
  tendsto_ae : Tendsto φ (ae T₁.volume) (ae T.volume)
  jetValue_eq (u : F.jets) : F₁.jetValue (a u) =ᵐ[T₁.volume] fun x => A x (F.jetValue u (φ x))
  apply_eq (f : Lp W 2 T.volume) : b f =ᵐ[T₁.volume] fun x => B x (f (φ x))

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I' L] [SigmaCompactSpace L] [FiniteDimensional ℝ E₁']
  [MeasurableSpace E₁'] [BorelSpace E₁'] [MeasurableSpace L₁] [BorelSpace L₁]
  [BoundarylessManifold I₁' L₁] [SigmaCompactSpace L₁] {F' : MetricBundle T' V}
  {F₁' : MetricBundle T₁' V₁} {a : F.jets ≃L[ℝ] F₁.jets}
  {b : Lp W 2 T.volume ≃L[ℝ] Lp W₁ 2 T₁.volume} {a' : F'.jets ≃L[ℝ] F₁'.jets}
  {b' : Lp W 2 T'.volume ≃L[ℝ] Lp W₁ 2 T₁'.volume}

/-- Functions which are cut off before and after they are carried along. -/
private theorem cutLp_eq {h : T'.IsSharedCutoff T j δ χ ψ} {h₁ : T₁'.IsSharedCutoff T₁ j₁ δ₁ χ₁ ψ₁}
    (hφ' : Tendsto φ' (ae T₁'.volume) (ae T'.volume)) (hχ : ∀ x, χ₁ x = χ (φ' x))
    (hB : ∀ x, χ₁ x ≠ 0 → φ (j₁ x) = j (φ' x) ∧ B (j₁ x) = B' x)
    {f : Lp W 2 T.volume} {f₁ : Lp W₁ 2 T₁.volume} (hf : f₁ =ᵐ[T₁.volume] fun x => B x (f (φ x)))
    {g : Lp W₁ 2 T₁'.volume} (hg : g =ᵐ[T₁'.volume] fun x => B' x (h.cutLp W f (φ' x))) :
    h₁.cutLp W₁ f₁ = g := by
  refine Lp.ext ?_
  filter_upwards [hg, h₁.coeFn_cutLp f₁, h₁.toIsIdentification.ae_comp hf,
    hφ'.eventually (h.coeFn_cutLp f)] with x h2 h3 h4 h5
  rw [h2, h3, h5, ← hχ]
  rcases eq_or_ne (χ₁ x) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul, map_zero]
  · rw [h4 (not_imp_comm.1 h₁.eq_zero h0), (hB x h0).1, (hB x h0).2, map_smul]

variable [T2Space L] [T2Space L₁]

/-- Sections which are cut off before and after they are carried along. -/
private theorem cut_eq {h : T'.IsSharedCutoff T j δ χ ψ} {hF : F'.IsIdentification F j}
    {h₁ : T₁'.IsSharedCutoff T₁ j₁ δ₁ χ₁ ψ₁} {hF₁ : F₁'.IsIdentification F₁ j₁}
    (ha : IsCarriedAlong a b φ A B) (ha' : IsCarriedAlong a' b' φ' A' B')
    (hχ : ∀ x, χ₁ x = χ (φ' x))
    (hφ : ∀ x, χ₁ x ≠ 0 → φ (j₁ x) = j (φ' x) ∧ A (j₁ x) = A' x ∧ B (j₁ x) = B' x) :
    (∀ u, h₁.cutJets hF₁ (a u) = a' (h.cutJets hF u)) ∧
      ∀ f, h₁.cutLp W₁ (b f) = b' (h.cutLp W f) := by
  refine ⟨fun u => F₁'.injective_jetValue ?_, fun f => cutLp_eq ha'.tendsto_ae hχ
    (fun x hx => ⟨(hφ x hx).1, (hφ x hx).2.2⟩) (ha.apply_eq f) (ha'.apply_eq _)⟩
  have h2 := ha'.jetValue_eq (h.cutJets hF u)
  rw [h.jetValue_cutJets hF] at h2
  rw [h₁.jetValue_cutJets hF₁]
  exact cutLp_eq ha'.tendsto_ae hχ (fun x hx => ⟨(hφ x hx).1, (hφ x hx).2.1⟩) (ha.jetValue_eq u) h2

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I₁ M₁]
  [SigmaCompactSpace M₁] [T2Space M₁]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T'' : MetricFrame I'' R n}
  {E₁'' : Type*} [NormedAddCommGroup E₁''] [NormedSpace ℝ E₁''] [FiniteDimensional ℝ E₁'']
  [MeasurableSpace E₁''] [BorelSpace E₁''] {H₁'' : Type*} [TopologicalSpace H₁'']
  {I₁'' : ModelWithCorners ℝ E₁'' H₁''} {R₁ : Type*} [TopologicalSpace R₁] [ChartedSpace H₁'' R₁]
  [IsManifold I₁'' ∞ R₁] [MeasurableSpace R₁] [BorelSpace R₁] [BoundarylessManifold I₁'' R₁]
  [SigmaCompactSpace R₁] [T2Space R₁] {T₁'' : MetricFrame I₁'' R₁ n} {F'' : MetricBundle T'' V}
  {F₁'' : MetricBundle T₁'' V₁} {a'' : F''.jets ≃L[ℝ] F₁''.jets}
  {b'' : Lp W 2 T''.volume ≃L[ℝ] Lp W₁ 2 T₁''.volume} {φ'' : R₁ → R} {A'' : R₁ → V →L[ℝ] V₁}
  {B'' : R₁ → W →L[ℝ] W₁} {s : L → ℝ} {s' : R → ℝ} {s₁ : L₁ → ℝ} {s₁' : R₁ → ℝ} {r : ℝ}

/-- **Isomorphisms of sections** respect the cuts of necks if they agree with isomorphisms over the
halves. -/
theorem LongNeck.isCarried_pieces {X : LongNeck T' s T'' s' T r}
    {X₁ : LongNeck T₁' s₁ T₁'' s₁' T₁ r} {hF' : F'.IsIdentification F X.left}
    {hF'' : F''.IsIdentification F X.right} {hF₁' : F₁'.IsIdentification F₁ X₁.left}
    {hF₁'' : F₁''.IsIdentification F₁ X₁.right} (ha : IsCarriedAlong a b φ A B)
    (ha' : IsCarriedAlong a' b' φ' A' B') (ha'' : IsCarriedAlong a'' b'' φ'' A'' B'')
    (hs : ∀ x, neckLeft (s₁ x / r - 1) = neckLeft (s (φ' x) / r - 1))
    (hs' : ∀ x, neckLeft (s₁' x / r - 1) = neckLeft (s' (φ'' x) / r - 1))
    (h' : ∀ x, s₁ x < 3 / 2 * r →
      φ (X₁.left x) = X.left (φ' x) ∧ A (X₁.left x) = A' x ∧ B (X₁.left x) = B' x)
    (h'' : ∀ x, s₁' x < 3 / 2 * r →
      φ (X₁.right x) = X.right (φ'' x) ∧ A (X₁.right x) = A'' x ∧ B (X₁.right x) = B'' x) :
    (X.pieces W hF' hF'').IsCarried (X₁.pieces W₁ hF₁' hF₁'') a b (a'.prodCongr a'')
      (b'.prodCongr b'') := by
  have h0 {t : ℝ} (ht : neckLeft (t / r - 1) ≠ 0) : t < 3 / 2 * r := by
    have h1 : t / r - 1 < 1 / 2 := not_le.1 fun h1 => ht (neckLeft_eq_zero h1)
    exact (div_lt_iff₀ X.pos).1 (by linarith)
  replace h' (x : L₁) (hx : neckLeft (s₁ x / r - 1) ≠ 0) := h' x (h0 hx)
  replace h'' (x : R₁) (hx : neckLeft (s₁' x / r - 1) ≠ 0) := h'' x (h0 hx)
  have h1 {y : M₁} := symm_eq (h := X.isSharedCutoff) (h₁ := X₁.isSharedCutoff) hs h' (y := y)
  have h2 {y : M₁} := symm_eq (h := X.swap.isSharedCutoff) (h₁ := X₁.swap.isSharedCutoff) hs' h''
    (y := y)
  have e1 := cut_eq (h := X.isSharedCutoff) (hF := hF') (h₁ := X₁.isSharedCutoff) (hF₁ := hF₁') ha
    ha' hs h'
  have e2 := cut_eq (h := X.swap.isSharedCutoff) (hF := hF'') (h₁ := X₁.swap.isSharedCutoff)
    (hF₁ := hF₁'') ha ha'' hs' h''
  have e3 := cut_eq (h := X.isSharedCutoff.symm) (hF := hF'.symm) (h₁ := X₁.isSharedCutoff.symm)
    (hF₁ := hF₁'.symm) ha' ha (fun y => eq_of_ne_zero (X.neckLeft_sq_add _) (X₁.neckLeft_sq_add y)
      (fun hy => (h1 hy).1) fun hy => (h2 hy).1) fun y hy => (h1 hy).2
  have e4 := cut_eq (h := X.swap.isSharedCutoff.symm) (hF := hF''.symm)
    (h₁ := X₁.swap.isSharedCutoff.symm) (hF₁ := hF₁''.symm) ha'' ha (fun y => eq_of_ne_zero
      ((add_comm _ _).trans (X.neckLeft_sq_add _)) ((add_comm _ _).trans (X₁.neckLeft_sq_add y))
        (fun hy => (h2 hy).1) fun hy => (h1 hy).1) fun y hy => (h2 hy).2
  exact {
    cut u := Prod.ext (e1.1 u) (e2.1 u)
    cutF w := Prod.ext (e1.2 w) (e2.2 w)
    glue v := (congrArg₂ (· + ·) (e3.1 v.1) (e4.1 v.2)).trans (map_add _ _ _).symm
    glueF v := (congrArg₂ (· + ·) (e3.2 v.1) (e4.2 v.2)).trans (map_add _ _ _).symm }

end Neck

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [FiniteDimensional ℝ E₁'] [MeasurableSpace E₁'] [BorelSpace E₁'] {J₁ : ModelWithCorners ℝ E₁' H₁'}
  [J₁.Boundaryless] {T : MetricFrame I M (n + 1)} {T₁ : MetricFrame I₁ M₁ (n + 1)}

/-- **Isomorphisms of sections over cylinders** respect their cuts if they do not depend on the
time. -/
theorem MetricFrame.End.isCarried_laterPieces_along {Ψ : T.End J} {Ψ₁ : T₁.End J₁}
    {F₀ : MetricBundle Ψ.frame.cylinder V} {F₁ : MetricBundle Ψ₁.frame.cylinder V₁}
    (hF₀ : ∀ c, F₀.IsIdentification F₀ (translate Ψ.Slice c))
    (hF₁ : ∀ c, F₁.IsIdentification F₁ (translate Ψ₁.Slice c)) (hs : Ψ₁.sign = Ψ.sign)
    {σ : Ψ₁.Slice → Ψ.Slice} {a₀ : F₀.jets ≃L[ℝ] F₁.jets}
    {b₀ : Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W₁ 2 Ψ₁.frame.cylinder.volume}
    {A₀ : Ψ₁.Slice → V →L[ℝ] V₁} {B₀ : Ψ₁.Slice → W →L[ℝ] W₁}
    (ha₀ : IsCarriedAlong a₀ b₀ (fun p => (p.1, σ p.2)) (fun p => A₀ p.2) fun p => B₀ p.2) (c : ℝ)
    (r : Ioi (0 : ℝ)) :
    (laterPieces W hF₀ c r).IsCarried (laterPieces W₁ hF₁ c r) a₀ b₀ (a₀.prodCongr a₀)
      (b₀.prodCongr b₀) := by
  refine LongNeck.isCarried_pieces ha₀ ha₀ ha₀ (fun _ => by rw [hs]) (fun _ => by rw [hs])
    (fun _ _ => ⟨rfl, rfl, rfl⟩) fun p _ => ⟨Prod.ext ?_ rfl, rfl, rfl⟩
  show p.1 + Ψ₁.sign * _ = p.1 + Ψ.sign * _
  rw [hs]

/-- **Automorphisms of the fibres** which do not depend on the time respect the cuts of a
cylinder. -/
theorem MetricFrame.End.isCarried_laterPieces {Ψ : T.End J}
    {F₀ : MetricBundle Ψ.frame.cylinder V}
    (hF₀ : ∀ c, F₀.IsIdentification F₀ (translate Ψ.Slice c)) {a₀ : F₀.jets ≃L[ℝ] F₀.jets}
    {b₀ : Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    {A₀ : Ψ.Slice → V →L[ℝ] V} {B₀ : Ψ.Slice → W →L[ℝ] W}
    (ha₀ : ∀ u, F₀.jetValue (a₀ u) =ᵐ[Ψ.frame.cylinder.volume] fun p => A₀ p.2 (F₀.jetValue u p))
    (hb₀ : ∀ f, b₀ f =ᵐ[Ψ.frame.cylinder.volume] fun p => B₀ p.2 (f p)) (c : ℝ)
    (r : Ioi (0 : ℝ)) :
    (laterPieces W hF₀ c r).IsCarried (laterPieces W hF₀ c r) a₀ b₀ (a₀.prodCongr a₀)
      (b₀.prodCongr b₀) :=
  isCarried_laterPieces_along hF₀ hF₀ rfl (σ := id) ⟨tendsto_id, ha₀, hb₀⟩ c r

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} {k : κ} {R : ℝ}

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
private theorem lateTimeOn_apply (h : IsEndSystem τ Φ) {p : ℝ × (Φ k).Slice}
    (hp : 3 < (Φ k).sign * p.1) : lateTimeOn τ Φ {k} ((Φ k).map p) = (Φ k).sign * p.1 - 3 := by
  rw [h.lateTimeOn_map (mem_singleton k) (((Φ k).mem_source_map p).2 (by linarith)),
    lateTime_of_ge (by linarith)]
  ring

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
private theorem exists_apply_eq (h : IsEndSystem τ Φ) (hR : 0 ≤ R) {x : M}
    (hx : R < lateTimeOn τ Φ {k} x) : ∃ p, R + 3 < (Φ k).sign * p.1 ∧ (Φ k).map p = x := by
  obtain ⟨_, rfl, p, hp, rfl⟩ := h.lateTimeOn_pos_iff.1 (hR.trans_lt hx)
  rw [lateTimeOn_apply h hp] at hx
  exact ⟨p, by linarith, rfl⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {F : MetricBundle T V} {F' : MetricBundle (Φ k).frame.cylinder V}

section Along

variable [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M₁]
  [BorelSpace M₁] [BoundarylessManifold I₁ M₁] [SigmaCompactSpace M₁] [T2Space M₁]
  {κ₁ : Type*} {τ₁ : M₁ → ℝ} {Φ₁ : κ₁ → T₁.End J₁} {k₁ : κ₁} {F₁ : MetricBundle T₁ V}
  {F₁' : MetricBundle (Φ₁ k₁).frame.cylinder V} {φ : M₁ → M} {σ : (Φ₁ k₁).Slice → (Φ k).Slice}

/-- **Isomorphisms of sections** which do not depend on the time far out on an end respect the cuts
of this end. -/
theorem IsEndSystem.eventually_isCarried_along (h : IsEndSystem τ Φ) (h₁ : IsEndSystem τ₁ Φ₁)
    (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
    (hF : F'.IsIdentification F (Φ k).map)
    (hF₁' : ∀ c, F₁'.IsIdentification F₁' (translate (Φ₁ k₁).Slice c))
    (hF₁ : F₁'.IsIdentification F₁ (Φ₁ k₁).map) (hs : (Φ₁ k₁).sign = (Φ k).sign)
    (hφ : Injective φ) (hσ : Surjective σ)
    (hj : ∀ p, R < (Φ k).sign * p.1 → φ ((Φ₁ k₁).map p) = (Φ k).map (p.1, σ p.2))
    {a : F.jets ≃L[ℝ] F₁.jets} {b : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T₁.volume}
    {a₀ : F'.jets ≃L[ℝ] F₁'.jets}
    {b₀ : Lp W 2 (Φ k).frame.cylinder.volume ≃L[ℝ] Lp W 2 (Φ₁ k₁).frame.cylinder.volume}
    {A : M₁ → V →L[ℝ] V} {B : M₁ → W →L[ℝ] W} {A₀ : (Φ₁ k₁).Slice → V →L[ℝ] V}
    {B₀ : (Φ₁ k₁).Slice → W →L[ℝ] W} (ha : IsCarriedAlong a b φ A B)
    (ha₀ : IsCarriedAlong a₀ b₀ (fun p => (p.1, σ p.2)) (fun p => A₀ p.2) fun p => B₀ p.2)
    (hA : ∀ p, R < (Φ k).sign * p.1 → A ((Φ₁ k₁).map p) = A₀ p.2)
    (hB : ∀ p, R < (Φ k).sign * p.1 → B ((Φ₁ k₁).map p) = B₀ p.2) :
    ∀ᶠ r in atTop, (h.pieces k W hF' hF r).IsCarried (h₁.pieces k₁ W hF₁' hF₁ r) a b
      (a.prodCongr a₀) (b.prodCongr b₀) := by
  have h2 {p : ℝ × (Φ₁ k₁).Slice} (hp : max 0 R + 3 < (Φ k).sign * p.1) :
      lateTimeOn τ₁ Φ₁ {k₁} ((Φ₁ k₁).map p) = lateTimeOn τ Φ {k} (φ ((Φ₁ k₁).map p)) := by
    have h2 : 3 < (Φ k).sign * p.1 := (le_add_of_nonneg_left (le_max_left 0 R)).trans_lt hp
    rw [hj p ((le_max_right 0 R).trans_lt (by linarith)), lateTimeOn_apply h₁ (hs ▸ h2),
      lateTimeOn_apply h h2, hs]
  filter_upwards [eventually_ge_atTop (⟨max 1 (2 * R), mem_Ioi.2 (by positivity)⟩ : Ioi (0 : ℝ))]
    with r hr
  have hR : 2 * R ≤ r := (le_max_right _ _).trans hr
  refine LongNeck.isCarried_pieces ha ha ha₀ (fun x => ?_) (fun _ => by rw [hs])
    (fun _ _ => ⟨rfl, rfl, rfl⟩) fun p hp => ?_
  · have h3 {t : ℝ} (ht : t ≤ max 0 R) : neckLeft (t / r - 1) = 1 := by
      refine neckLeft_eq_one ?_
      rw [sub_le_iff_le_add, div_le_iff₀ r.2]
      rcases le_max_iff.1 ht with ht | ht
      · linarith [mem_Ioi.1 r.2]
      · linarith
    rcases lt_or_ge (max 0 R) (lateTimeOn τ₁ Φ₁ {k₁} x) with h4 | h4
    · obtain ⟨p, hp, rfl⟩ := exists_apply_eq h₁ (le_max_left 0 R) h4
      rw [h2 (hs ▸ hp)]
    rcases lt_or_ge (max 0 R) (lateTimeOn τ Φ {k} (φ x)) with h5 | h5
    · obtain ⟨⟨t, y⟩, hp, h6⟩ := exists_apply_eq h (le_max_left 0 R) h5
      obtain ⟨y, rfl⟩ := hσ y
      obtain rfl : (Φ₁ k₁).map (t, y) = x :=
        hφ ((hj (t, y) ((le_max_right 0 R).trans_lt (by linarith))).trans h6)
      rw [h2 hp]
    · rw [h3 h4, h3 h5]
  · have h1 : R < (Φ k).sign * (p.1 + (Φ₁ k₁).sign * (2 * r + 3)) := by
      rw [hs] at hp ⊢
      linear_combination hp + hR / 2 - (2 * r + 3) * (Φ k).sign_mul_self
    refine ⟨(hj _ h1).trans ?_, hA _ h1, hB _ h1⟩
    rw [hs]
    rfl

end Along

/-- **Automorphisms of the fibres** which do not depend on the time far out on the end `k` respect
the cuts of this end. -/
theorem IsEndSystem.eventually_isCarried (h : IsEndSystem τ Φ)
    (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
    (hF : F'.IsIdentification F (Φ k).map) {a : F.jets ≃L[ℝ] F.jets}
    {b : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T.volume} {a₀ : F'.jets ≃L[ℝ] F'.jets}
    {b₀ : Lp W 2 (Φ k).frame.cylinder.volume ≃L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}
    {A : M → V →L[ℝ] V} {B : M → W →L[ℝ] W} {A₀ : (Φ k).Slice → V →L[ℝ] V}
    {B₀ : (Φ k).Slice → W →L[ℝ] W}
    (ha : ∀ u, F.jetValue (a u) =ᵐ[T.volume] fun x => A x (F.jetValue u x))
    (hb : ∀ f, b f =ᵐ[T.volume] fun x => B x (f x))
    (ha₀ : ∀ u, F'.jetValue (a₀ u) =ᵐ[(Φ k).frame.cylinder.volume]
      fun p => A₀ p.2 (F'.jetValue u p))
    (hb₀ : ∀ f, b₀ f =ᵐ[(Φ k).frame.cylinder.volume] fun p => B₀ p.2 (f p))
    (hA : ∀ p, R < (Φ k).sign * p.1 → A ((Φ k).map p) = A₀ p.2)
    (hB : ∀ p, R < (Φ k).sign * p.1 → B ((Φ k).map p) = B₀ p.2) :
    ∀ᶠ r in atTop, (h.pieces k W hF' hF r).IsCarried (h.pieces k W hF' hF r) a b
      (a.prodCongr a₀) (b.prodCongr b₀) :=
  h.eventually_isCarried_along h hF' hF hF' hF rfl injective_id surjective_id (fun _ _ => rfl)
    ⟨tendsto_id, ha, hb⟩ ⟨tendsto_id, ha₀, hb₀⟩ hA hB

end FurtherProofs.InstantonKnot
