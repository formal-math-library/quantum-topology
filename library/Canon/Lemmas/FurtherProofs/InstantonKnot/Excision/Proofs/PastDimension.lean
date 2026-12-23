/-
The top summand of an excision is not larger than the tensor product of those of its pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Splitting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Proofs.ModelDuals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.TopTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.CylinderValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.PastOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimeValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TopValue

/-!
# The dimension of the top summand of an excision

The join of the cylinder over the result `B` of an excision is cut at time zero into a bordism from
`B` to the pieces `A` and `P` and a bordism back.  On the top summand of `B` the join is the
cylinder, so the map of the first bordism is injective there.  Its values lie in the tensor product
of the top summands of `A` and `P`.

## Main result

* `FurtherProofs.InstantonKnot.Excision.IsModel.finrank_top_le`: so the dimension of the top
  summand of `B` is at most the product of those of `A` and `P`.
-/

open Set Module Function InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Join (copy)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FloerSlice (dualPair update_dualPair_inl update_dualPair_inr)

section Algebra

variable {H V : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H] [AddCommGroup V]
  [Module ℂ V] {R P : End ℂ H} {g : ℤ}

/-- A map to the forms on the forms which takes operators to each other takes the top summand to
elements of the top summand. -/
private theorem exists_mem_topEigenspace {R' P' : End ℂ V} (f : V →ₗ[ℂ] Dual ℂ (Dual ℂ H))
    (hR : ∀ z φ, f (R' z) φ = f z (φ ∘ₗ R)) (hP : ∀ z φ, f (P' z) φ = f z (φ ∘ₗ P)) {z : V}
    (hz : z ∈ topEigenspace R' P' g) : ∃ x ∈ topEigenspace R P g, ∀ φ, f z φ = φ x := by
  obtain ⟨x, hx⟩ := (evalEquiv ℂ H).surjective (f z)
  refine ⟨x, (AdmissibleFloer.apply_mem_topEigenspace_iff (evalEquiv ℂ H)
    (R' := R.dualMap.dualMap) (P' := P.dualMap.dualMap) (fun _ => rfl) (fun _ => rfl) g x).1 ?_,
    fun φ => by rw [← hx]; rfl⟩
  rw [hx]
  exact mem_topEigenspace_dualMap f hR hP hz

/-- The even and the odd part of an element of the top summand lie in the top summand. -/
private theorem exists_add_eq {part : ZMod 2 → Submodule ℂ H} (hRP : Commute R P)
    (hc : IsCompl (part 0) (part 1)) (hR : ∀ p, ∀ x ∈ part p, R x ∈ part p)
    (hP : ∀ p, ∀ x ∈ part p, P x ∈ part p) {z : H} (hz : z ∈ topEigenspace R P g) :
    ∃ y : ZMod 2 → H, (∀ p, y p ∈ part p ∧ y p ∈ topEigenspace R P g) ∧
      ∀ p, y p + y (p + 1) = z := by
  obtain ⟨β, _, b, d, S, hb, -, hS, hS', -, -⟩ := exists_basis_topEigenspace hRP hc hR hP g
  refine ⟨fun p => ∑ i, if d i = p then b.coord i z • b i else 0, fun p =>
    ⟨sum_mem fun i _ => ?_, sum_mem fun i _ => ?_⟩, fun p => ?_⟩
  · split_ifs with h
    exacts [h ▸ Submodule.smul_mem _ _ (hb i), zero_mem _]
  · by_cases hi : i ∈ S
    · split_ifs
      exacts [Submodule.smul_mem _ _ (hS i hi), zero_mem _]
    · simp [hS' z hz i hi]
  · rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← b.sum_repr z]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain h | h : d i = p ∨ d i = p + 1 := (by decide : ∀ p q : ZMod 2, p = q ∨ p = q + 1) _ _
    all_goals simp [h]

end Algebra

namespace Excision.IsModel

variable {A P B : FloerSlice} {E : Excision A.marked P.marked B.marked}
  {C : SliceCrossing (Sum.elim (fun _ : Unit => A) fun _ : Unit => P) fun _ : Unit => B}
  {e : E.S ≃ₜ C.Surface} {J : C.symm.Join} {r : SliceCrossing.TimeCut J}
  {W : Bordism (fun _ : Unit => B) (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)}
  {w : B.homology →ₗ[ℂ] Dual ℂ A.homology →ₗ[ℂ] Dual ℂ P.homology →ₗ[ℂ] ℂ}

/-- The surface of `B` may be moved to `A` and to `P`. -/
private theorem apply_mu (h : E.IsModel C e) (F : Values) (L : OperatorLaws) (hW : r.IsPast W)
    (hw : ∀ z φ ψ, w z φ ψ = F.value W (fun _ => z) (dualPair φ ψ)) (z φ ψ) :
    w (B.orientation.muOfMap E.dual z) φ ψ = w z (φ ∘ₗ A.orientation.muOfMap E.dualLeft) ψ ∧
      w (B.orientation.muOfMap E.dual z) φ ψ = w z φ (ψ ∘ₗ P.orientation.muOfMap E.dualRight) := by
  obtain ⟨D, hD, hDd, h1, h2, h3, h4⟩ := h.exists_dual
  obtain ⟨D', hD', hDd', h5, -⟩ := h.exists_dual'
  have hc {N : FloerSlice} : N.orientation.muOfMap (fun _ => -1) = 0 := by
    have := (L.isAdditive_mu N.orientation).exp (f := fun _ => Real.pi) contMDiff_const
    simpa using this
  have h6 (b : Bool) : w (B.orientation.muOfMap E.dual z) φ ψ =
      w z (φ ∘ₗ A.orientation.muOfMap fun y => D b (C.slice (.inl ()) y)) ψ +
        w z φ (ψ ∘ₗ P.orientation.muOfMap fun y => D b (C.slice (.inr ()) y)) := by
    have h7 := hW.value_mu_dual F L (hD' true) (hDd' true) (hD b) (hDd b) (fun _ => z)
      (dualPair φ ψ)
    refine (hw _ _ _).trans ((congrArg (fun x => F.value W x (dualPair φ ψ)) ?_).trans
      (((Fintype.sum_unique _).symm.trans (h7.trans (Fintype.sum_sum_type _))).trans
        (congrArg₂ (· + ·) ((Fintype.sum_unique _).trans ?_) ((Fintype.sum_unique _).trans ?_))))
    · exact funext fun i => (congrArg (fun θ => B.orientation.muOfMap θ z) (funext h5)).symm.trans
        (update_self (β := fun _ => B.homology) i _ _).symm
    · exact (congrArg (F.value W fun _ => z) (update_dualPair_inl φ _ ψ)).trans (hw _ _ _).symm
    · exact (congrArg (F.value W fun _ => z) (update_dualPair_inr φ ψ _)).trans (hw _ _ _).symm
  have hl {R R₁ : End ℂ A.homology} {R' : End ℂ P.homology} (h : R₁ = R) (h' : R' = 0) :
      w z (φ ∘ₗ R₁) ψ + w z φ (ψ ∘ₗ R') = w z (φ ∘ₗ R) ψ := by simp [h, h']
  have hr {R R₁ : End ℂ P.homology} {R' : End ℂ A.homology} (h : R₁ = R) (h' : R' = 0) :
      w z (φ ∘ₗ R') ψ + w z φ (ψ ∘ₗ R₁) = w z φ (ψ ∘ₗ R) := by simp [h, h']
  exact ⟨(h6 true).trans (hl (congrArg A.orientation.muOfMap (funext h1))
      ((congrArg P.orientation.muOfMap (funext h2)).trans hc)),
    (h6 false).trans (hr (congrArg P.orientation.muOfMap (funext h4))
      ((congrArg A.orientation.muOfMap (funext h3)).trans hc))⟩

/-- A point may be moved from `B` to `A` and to `P`. -/
private theorem apply_muPoint (h : E.IsModel C e) (F : Values) (hW : r.IsPast W)
    (hw : ∀ z φ ψ, w z φ ψ = F.value W (fun _ => z) (dualPair φ ψ)) (z φ ψ) :
    w (B.orientation.muPoint z) φ ψ = w z (φ ∘ₗ A.orientation.muPoint) ψ ∧
      w (B.orientation.muPoint z) φ ψ = w z φ (ψ ∘ₗ P.orientation.muPoint) := by
  obtain ⟨s, hs⟩ := e.surjective C.nonempty_surface.some
  have hC := C.isCrossing.isReglued
  have h0 (b : Bool) : C.glue (C.collar (copy b (e s), 1)) ∉ range fun p => C.collar' (p, 0) := by
    rw [hC.apply_mem_iff]
    rintro ⟨p, hp⟩
    exact zero_ne_one (congrArg Prod.snd (hC.isOpenEmbedding_source.injective hp))
  have hz : w (B.orientation.muPoint z) φ ψ =
      F.value W (update (fun _ => z) () (B.orientation.muPoint z)) (dualPair φ ψ) :=
    (hw _ _ _).trans (congrArg (fun x => F.value W x (dualPair φ ψ)) (funext fun i =>
      (update_self (β := fun _ => B.homology) i _ _).symm))
  constructor
  · refine hz.trans ((hW.value_muPoint F (k := .inl ()) (y := E.glue (.inl (E.left (s, 1))))
      (y' := E.left (s, 1)) (fun h1 => h0 true ?_) ?_ (fun _ => z) (dualPair φ ψ)).trans
        ((congrArg (F.value W fun _ => z) (update_dualPair_inl φ _ ψ)).trans (hw _ _ _).symm))
    · rwa [h.collar_true, h.glue_inl]
    · exact C.glue.eq_symm_apply.2 (h.glue_inl _)
  · refine hz.trans ((hW.value_muPoint F (k := .inr ()) (y := E.glue (.inr (E.right (s, 1))))
      (y' := E.right (s, 1)) (fun h1 => h0 false ?_) ?_ (fun _ => z) (dualPair φ ψ)).trans
        ((congrArg (F.value W fun _ => z) (update_dualPair_inr φ ψ _)).trans (hw _ _ _).symm))
    · rwa [h.collar_false, h.glue_inr]
    · exact C.glue.eq_symm_apply.2 (h.glue_inr _)

/-- On the top summand the join is the cylinder. -/
private theorem exists_value_eq (h : E.IsModel C e) (F : Values) (L : OperatorLaws)
    {θ : C.product.Space → ℂ} (hθ : C.IsProjection θ) (hg : finrank ℂ (topEigenspace
      (C.product.orientation.muOfMap θ) C.product.orientation.muPoint E.genus) ≤ 1)
    {X : Bordism (fun _ : Unit => B) fun _ : Unit => B} {a S}
    (hX : X.IsLined J.frame J.line univ (fun i p => J.left (C.symm.early i p))
      (fun i p => J.left (C.symm.late i p)) a S) :
    ∃ σ : (Unit → ZMod 2) → (Unit → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      ∀ z ∈ topEigenspace (B.orientation.muOfMap E.dual) B.orientation.muPoint E.genus, ∀ ξ p q,
        z ∈ B.part p → (∀ v ∈ B.part (q + 1), ξ v = 0) →
        F.value X (fun _ => z) (fun _ => ξ) = σ (fun _ => p) (fun _ => q) * ξ z := by
  obtain ⟨D, hD, hDd, -, h1⟩ := h.exists_dual'
  have hr : range (C.slice' ()) = univ := eq_univ_of_forall fun y => by
    obtain ⟨⟨i, y⟩, rfl⟩ := C.isDivision'.bijective.surjective y
    exact ⟨y, rfl⟩
  obtain ⟨σ, hσ, hσ'⟩ := J.exists_value_eq F L hθ hg (fun {T X a S} hT hX => by
    have hX' : X.IsLined T (fun p => C.symm.line p.2) (univ ×ˢ range (C.slice' ()))
        (fun _ p => (p.1 - Join.far, C.slice' () p.2))
        (fun _ p => (p.1 + Join.far, C.slice' () p.2)) a S := by
      rw [hr, univ_prod_univ]
      exact hX
    obtain ⟨σ, hσ, hσ'⟩ := F.exists_value_eq_of_slice hT (C.isDivision'.isLocalDiffeomorph ())
      (C.isDivision'.preserves ()) (C.isDivision'.bijective.injective.comp
        (sigma_mk_injective (i := ()))) (C.isOfLine' ()) (Real.exp_pos _).le hX'
    exact ⟨fun _ _ => σ, fun _ _ => hσ, fun x ξ p q _ _ => by rw [hσ', Fintype.prod_unique]⟩) hX
  refine ⟨σ, hσ, fun z hz ξ p q hp hq => (hσ' (fun _ => z) (fun _ => ξ) (fun _ => p) (fun _ => q)
    (fun _ => hp) (fun _ => hq) (j := fun _ => ()) (D := D)
      ⟨fun b s => hr.ge (mem_univ _), hD, hDd, fun b => ?_⟩).trans
        (congrArg _ (Fintype.prod_unique _))⟩
  have h2 := (C.isDivision'.isLocalDiffeomorph ()).contMDiff
  have h3 := (L.isAdditive_mu B.orientation).eq_of_sameClassOn E.isOddSurface.toIsCircleMap
    ⟨(hD b).contMDiff.comp h2, fun y => (hD b).norm_eq_one _⟩ (h1 b)
  exact (congrArg (fun R => z ∈ topEigenspace R B.orientation.muPoint E.genus) h3).mpr hz

/-- The map of the first half of the join is injective on the top summand. -/
private theorem eq_zero (h : E.IsModel C e) (F : Values) (L : OperatorLaws)
    {θ : C.product.Space → ℂ} (hθ : C.IsProjection θ) (hg : finrank ℂ (topEigenspace
      (C.product.orientation.muOfMap θ) C.product.orientation.muPoint E.genus) ≤ 1)
    (hW : r.IsPast W)
    (hw : ∀ z φ ψ, w z φ ψ = F.value W (fun _ => z) (dualPair φ ψ)) {z}
    (hz : z ∈ topEigenspace (B.orientation.muOfMap E.dual) B.orientation.muPoint E.genus)
    (h0 : ∀ φ ψ, w z φ ψ = 0) : z = 0 := by
  obtain ⟨X, a, S, W', σ, hX, -, hσ⟩ := r.exists_value_eq F hW
  obtain ⟨τ, hτ, hτ'⟩ := h.exists_value_eq F L hθ hg hX
  obtain ⟨s, hs⟩ := F.exists_degree W
  have hE := E.isOddSurface.toIsCircleMap
  have hB := B.isParity
  obtain ⟨y, hy, hyz⟩ := exists_add_eq (L.commute_muPoint B.orientation hE)
    (L.isCompl_parityPart B.orientation hB) (L.mu_mem_parityPart B.orientation hB hE)
    (L.muPoint_mem_parityPart B.orientation hB) hz
  choose β hβ b d hb hb' using fun k : Unit ⊕ Unit =>
    (Sum.elim (fun _ : Unit => A) (fun _ : Unit => P) k).exists_basis
  suffices h1 : ∀ p, y p = 0 by rw [← hyz 0, h1, h1, add_zero]
  intro p
  have h0 (φ ψ) : w (y p) φ ψ + w (y (p + 1)) φ ψ = 0 := by
    have h1 := h0 φ ψ
    rwa [← hyz p, map_add, LinearMap.add_apply, LinearMap.add_apply] at h1
  -- the two parts have different degrees, so both have the value zero
  have h1 (i : ∀ k, β k) : F.value W (fun _ => y p) (fun k => (b k).coord (i k)) = 0 := by
    have h2 (q) : F.value W (fun _ => y q) (fun k => (b k).coord (i k)) =
        w (y q) ((b (.inl ())).coord (i (.inl ()))) ((b (.inr ())).coord (i (.inr ()))) :=
      (congrArg (F.value W fun _ => y q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans
        (hw _ _ _).symm
    have h3 (q) := hs (fun _ => y q) _ (fun _ => q) (fun k => d k (i k)) (fun _ => (hy q).1)
      fun k => hb' k (i k)
    by_contra hne
    have h4 := (h3 p hne).symm.trans (h3 (p + 1) fun h4 => hne ?_)
    · simp at h4
    · have h5 := h0 ((b (.inl ())).coord (i (.inl ()))) ((b (.inr ())).coord (i (.inr ())))
      rwa [← h2, ← h2, h4, add_zero] at h5
  obtain ⟨γ, _, c, f, -, hc⟩ := B.exists_basis
  refine c.ext_elem fun i => ?_
  have h2 := hτ' (y p) (hy p).2 (c.coord i) p (f i) (hy p).1 (hc i)
  rw [hσ b d hb hb' (fun _ => y p) (fun _ => c.coord i) (fun _ => p) (fun _ => f i)
    (fun _ => (hy p).1) fun _ => hc i, Finset.sum_eq_zero fun i _ => by
      rw [h1, mul_zero, zero_mul]] at h2
  simpa [hτ] using h2.symm

/-- **The top summand of an excision** is not larger than the tensor product of the top summands of
its pieces. -/
theorem finrank_top_le (h : E.IsModel C e) (F : Values) (L : OperatorLaws)
    (hE : ∀ {K : Marked} {θ : K.Y → ℂ}, IsOddSurface K.curve θ E.genus → IsProduct E.S θ →
      ∀ {a : FloerData K.orientation K.curve} (d : OrientationData a),
        finrank ℂ (topEigenspace (d.muOfMap θ) d.muPoint E.genus) ≤ 1) :
    finrank ℂ (topEigenspace (B.orientation.muOfMap E.dual) B.orientation.muPoint E.genus) ≤
      finrank ℂ (topEigenspace (A.orientation.muOfMap E.dualLeft) A.orientation.muPoint E.genus) *
        finrank ℂ
          (topEigenspace (P.orientation.muOfMap E.dualRight) P.orientation.muPoint E.genus) := by
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := h.exists_isProjection
  obtain ⟨J⟩ := C.symm.nonempty_join
  obtain ⟨r⟩ := SliceCrossing.nonempty_timeCut J
  obtain ⟨W, hW⟩ := r.exists_isPast
  obtain ⟨w, hw⟩ := F.exists_trilinear W
  have h1 := h.apply_mu F L hW hw
  have h2 := h.apply_muPoint F hW hw
  exact finrank_le_of_apply_eq_zero
    (fun z hz => h.eq_zero F L hθ (hE hθ1 hθ2 C.product.orientation) hW hw hz)
    (fun z hz ψ => exists_mem_topEigenspace (w.compr₂ (LinearMap.applyₗ ψ))
      (fun z φ => (h1 z φ ψ).1) (fun z φ => (h2 z φ ψ).1) hz)
    fun z hz φ => exists_mem_topEigenspace (w.flip φ) (fun z ψ => (h1 z φ ψ).2)
      (fun z ψ => (h2 z φ ψ).2) hz

end Excision.IsModel

end FurtherProofs.InstantonKnot
