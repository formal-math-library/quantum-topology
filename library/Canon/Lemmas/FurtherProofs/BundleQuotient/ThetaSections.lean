/-
A bundle has an invertible determinant where its sections are determined by their values.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramRange
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameChange
import Canon.Lemmas.FurtherProofs.BundleQuotient.RankLemma
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaValues

/-!
# Bundles with an invertible determinant

Let `p i` be points of a torsor over the marked points `x i`.  The torsor has a frame of sections in
blocks with an invertible determinant exactly if `r`-tuples of sections are determined by their
values at the points `p i` for the covectors.

## Main statements

* `BundleQuotient.Setting.exists_isThetaFrame_iff`
-/

noncomputable section

open TensorProduct Module
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- Rows generate a self-paired bundle if the minors of their Gram matrix generate the ring. -/
theorem HopfAlgebra.AffineTorsor.span_eq_top_of_minors {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] {n a : ℕ} {c : Fin n → Fin n → H}
    {P : AffineTorsor k H B} {v : Fin a → P.rows c} {σ : Equiv.Perm (Fin n)}
    {G : Matrix (Fin a) (Fin a) B} (hσ : IsSelfPairing c σ)
    (hG : ∀ i j, algebraMap B P (G i j) = ∑ l, (v i : Fin n → P) l * (v j : Fin n → P) (σ l))
    (h : Ideal.span (Set.range fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦
      (G.submatrix p.1 p.2).det) = ⊤) : Submodule.span B (Set.range v) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  have hle : Ideal.span (Set.range fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦
      (G.submatrix p.1 p.2).det) ≤ (Submodule.span B (Set.range v)).comap
        (LinearMap.toSpanSingleton B _ y) := by
    rw [Ideal.span_le]
    rintro _ ⟨⟨f, g⟩, rfl⟩
    choose b hb using fun x y : P.rows c ↦ P.exists_algebraMap_eq_pairing hσ x y
    let W : Matrix (Fin n) (Fin n) P := Matrix.of fun i ↦ (v (f i) : Fin n → P)
    let V : Matrix (Fin n) (Fin n) P := Matrix.of fun l j ↦ (v (g j) : Fin n → P) (σ l)
    have hW : algebraMap B P (G.submatrix f g).det = W.det * V.det := by
      rw [← Matrix.det_mul, RingHom.map_det]
      congr 1
      ext i j
      simp [W, V, hG, Matrix.mul_apply]
    have hi (i : Fin n) : algebraMap B P
        (Matrix.of fun i' j ↦ b (Function.update (v ∘ f) i y i') (v (g j))).det =
          (W.updateRow i y).det * V.det := by
      rw [← Matrix.det_mul, RingHom.map_det]
      congr 1
      ext i' j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hb, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rcases eq_or_ne i' i with rfl | hne
      · simp [V]
      · simp [V, W, hne]
    have hy : (G.submatrix f g).det • y = ∑ i,
        (Matrix.of fun i' j ↦ b (Function.update (v ∘ f) i y i') (v (g j))).det • v (f i) := by
      ext l
      have h₁ := congrFun (Matrix.mulVec_cramer W.transpose (y : Fin n → P)) l
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
        Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at h₁
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply]
      simp only [Algebra.smul_def, hW, hi]
      rw [mul_right_comm, ← h₁, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).trans (mul_comm _ _)
    refine Submodule.mem_comap.2 ?_
    rw [LinearMap.toSpanSingleton_apply, hy]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨f i, rfl⟩)
  simpa using hle (h ▸ Submodule.mem_top : (1 : B) ∈ _)

/-- A large space whose elements are determined by values in blocks has a basis in the blocks. -/
theorem Module.exists_basis_of_values {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {π : ℕ → M →ₗ[k] M} (hπ : ∀ b x, π b (π b x) = π b x) {s : Finset ℕ}
    (hs : ∀ x, ∑ b ∈ s, π b x = x) {r e n a : ℕ} (hr : 0 < r) {β : Fin a → ℕ} {block : Fin n → ℕ}
    (hae : a = n * e) (ha : Module.Finite k M → a ≤ finrank k M)
    (hβ : ∀ b, Fintype.card {j // β j = b} = Fintype.card {i // block i = b} * e)
    {v : Fin (r * e) → Fin n → M →ₗ[k] k} (hv : ∀ i j b, block j ≠ b → ∀ x, v i j (π b x) = 0)
    {l : Fin (r * e) → Fin r → k}
    (hinj : ∀ u : Fin r → M, (∀ i j, ∑ t, l i t * v i j (u t) = 0) → u = 0) :
    ∃ w : Fin a → M, LinearIndependent k w ∧ ∀ j, π (β j) (w j) = w j := by
  let f : (Fin r → M) →ₗ[k] Fin (r * e) → Fin n → k :=
    LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ ∑ t, l i t • v i j ∘ₗ LinearMap.proj t
  have hf (u i j) : f u i j = ∑ t, l i t * v i j (u t) := by simp [f]
  have hf' : Function.Injective f := (injective_iff_map_eq_zero f).2 fun u hu ↦
    hinj u fun i j ↦ (hf u i j).symm.trans (congrFun (congrFun hu i) j)
  have : Module.Finite k M := .of_injective (f ∘ₗ LinearMap.single k (fun _ ↦ M) ⟨0, hr⟩)
    (hf'.comp (Pi.single_injective (M := fun _ : Fin r ↦ M) _))
  have hM : finrank k M ≤ a := by
    have h := LinearMap.finrank_le_finrank_of_injective hf'
    simp only [finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, mul_assoc] at h
    rw [hae, mul_comm]
    exact le_of_mul_le_mul_left h hr
  have hW : ⨆ b, LinearMap.range (π b) = ⊤ := eq_top_iff.2 fun x _ ↦ by
    rw [← hs x]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.mem_iSup_of_mem b ⟨x, rfl⟩
  have hb (b : ℕ) : finrank k (LinearMap.range (π b)) ≤ Fintype.card {j // β j = b} := by
    let S := LinearMap.range (π b)
    let g : (Fin r → S) →ₗ[k] Fin (r * e) → {i // block i = b} → k :=
      LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ (LinearMap.proj j.1 ∘ₗ LinearMap.proj i) ∘ₗ
        f ∘ₗ LinearMap.pi fun t ↦ S.subtype ∘ₗ LinearMap.proj t
    have hg : Function.Injective g := by
      refine (injective_iff_map_eq_zero g).2 fun u hu ↦ ?_
      have h0 : f (fun t ↦ (u t).1) = 0 := by
        refine funext fun i ↦ funext fun j ↦ ?_
        by_cases hj : block j = b
        · exact congrFun (congrFun hu i) ⟨j, hj⟩
        · refine (hf _ _ _).trans (Finset.sum_eq_zero fun t _ ↦ ?_)
          obtain ⟨x, hx⟩ := (u t).2
          rw [← hx, hv i j b hj, mul_zero]
      exact funext fun t ↦ Subtype.ext (congrFun ((injective_iff_map_eq_zero f).1 hf' _ h0) t)
    have h := LinearMap.finrank_le_finrank_of_injective hg
    simp only [finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, mul_assoc] at h
    rw [hβ, mul_comm]
    exact le_of_mul_le_mul_left h hr
  obtain ⟨w, hw⟩ := exists_basis_forall_mem (J := Fin a) hW β hb
    ((Fintype.card_fin a).trans ((ha this).antisymm hM))
  refine ⟨w, w.linearIndependent, fun j ↦ ?_⟩
  obtain ⟨x, hx⟩ := hw j
  rw [← hx, hπ]

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} [CommRing H]
  [HopfAlgebra k H] {D : Setting C H} {T : TwoChartTorsor H C k}
  {l : Fin (D.r * D.e) → Fin D.r → k} {p : Fin (D.r * D.e) → T.P₀ →ₐ[k] k}

/-- There are independent sections in blocks if sections are determined by their values. -/
theorem exists_independent_sections (hinj : ∀ u : Fin D.r → T.sections D.c D.m,
      (∀ i s, ∑ t, l i t * p i ((u t).1.1.1 s) = 0) → u = 0) :
    ∃ w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c, (∀ j, w j ∈ T.sections D.c D.m) ∧
      LinearIndependent k w ∧ ∀ j, D.component T (D.frameBlock j) (w j) = w j := by
  let π (b : ℕ) : T.sections D.c D.m →ₗ[k] T.sections D.c D.m :=
    (D.component T b).restrict fun _ hx ↦ D.component_mem_sections hx b
  let v (i : Fin (D.r * D.e)) (s : Fin D.n) : T.sections D.c D.m →ₗ[k] k :=
    (p i).toLinearMap ∘ₗ LinearMap.proj s ∘ₗ (T.P₀.rows D.c).subtype.restrictScalars k ∘ₗ
      LinearMap.fst k _ _ ∘ₗ (T.sections D.c D.m).subtype
  have hπ (b) (x) : π b (π b x) = π b x := Subtype.ext (D.component_component b x.1)
  have hs (x) : ∑ b ∈ Finset.univ.image D.block, π b x = x := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨D.sum_rowComponent x.1.1, D.sum_rowComponent x.1.2⟩
  have hv (i s b) (h : D.block s ≠ b) (x) : v i s (π b x) = 0 := by
    have h1 : (π b x).1.1.1 s = 0 := if_neg h
    exact (congrArg (p i) h1).trans (map_zero _)
  have hinj' (u : Fin D.r → T.sections D.c D.m) (hu : ∀ i s, ∑ t, l i t * v i s (u t) = 0) :
      u = 0 := hinj u hu
  have hval (b x) : (π b x).1 = D.component T b x.1 := rfl
  clear_value π v
  obtain ⟨w, hw, hwb⟩ := @exists_basis_of_values k (T.sections D.c D.m) inferInstance inferInstance
    inferInstance π hπ _ hs _ _ _ _ D.r_pos _ _ D.a_eq_mul (fun _ ↦ D.a_le_finrank_sections T)
    D.card_frameBlock v hv l hinj'
  exact ⟨fun j ↦ (w j).1, fun j ↦ (w j).2, hw.map' (T.sections D.c D.m).subtype
    (Submodule.ker_subtype _), fun j ↦ (hval _ _).symm.trans (congrArg Subtype.val (hwb j))⟩

omit [IsAlgClosed k] in
/-- The values of a combination of sections. -/
theorem sum_values_eq (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (ρ : Fin D.r → Fin D.a → k)
    (i : Fin (D.r * D.e)) (s : Fin D.n) :
    ∑ t, ∑ j, algebraMap k k (l i t) * ρ t j * p i ((w j).1.1 s) =
      ∑ t, l i t * p i ((∑ j, ρ t j • w j).1.1 s) := by
  let φ : T.P₀.rows D.c × T.P₁.rows D.c →ₗ[k] k :=
    (p i).toLinearMap ∘ₗ LinearMap.proj s ∘ₗ (T.P₀.rows D.c).subtype.restrictScalars k ∘ₗ
      LinearMap.fst k _ _
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h : φ (∑ j, ρ t j • w j) = ∑ j, ρ t j * φ (w j) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  refine .trans ?_ (congrArg (l i t * ·) h.symm)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

omit [IsAlgClosed k] in
/-- A point of the torsor over a marked point, in terms of functions with parameters. -/
theorem apply_algebraMap_eq_eval
    (hp : ∀ i a, p i (algebraMap _ T.P₀ ((1 : k) ⊗ₜ[k] a)) = D.x i a) (i : Fin (D.r * D.e))
    (b : k ⊗[k] C.A₀) : p i (algebraMap _ T.P₀ b) = D.eval i b := by
  induction b using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a =>
    have h : r ⊗ₜ[k] a = algebraMap k _ r * (1 : k) ⊗ₜ[k] a := by simp
    rw [h, map_mul, map_mul, ← IsScalarTower.algebraMap_apply k (k ⊗[k] C.A₀) T.P₀,
      AlgHom.commutes, map_mul, AlgHom.commutes, hp, eval, Algebra.TensorProduct.lift_tmul]
    simp

/-- **A bundle has an invertible determinant exactly if its sections are determined by values** at
points `p i` of the torsor over the marked points. -/
theorem exists_isThetaFrame_iff [CharZero k]
    (hp : ∀ i a, p i (algebraMap _ T.P₀ ((1 : k) ⊗ₜ[k] a)) = D.x i a) :
    (∃ w, D.IsThetaFrame l T w) ↔ ∀ u : Fin D.r → T.sections D.c D.m,
      (∀ i s, ∑ t, l i t * p i ((u t).1.1.1 s) = 0) → u = 0 := by
  have hp' := apply_algebraMap_eq_eval hp
  refine ⟨fun ⟨w, hw⟩ u hu ↦ ?_, fun hinj ↦ ?_⟩
  · obtain ⟨G₀, G₁, hG⟩ := T.exists_isGram D.isSelfPairing w
    choose ρ hρ using fun t ↦ (hw.isFrame.existsUnique _ (u t).2).exists
    simp only [TwoChartTorsor.baseSMul_eq_smul] at hρ
    have h := (D.theta_ne_zero_iff hG hp' l).1 (hw.isUnit_theta _ _ hG).ne_zero ρ fun i s ↦ by
      rw [sum_values_eq]
      simpa only [hρ] using hu i s
    refine funext fun t ↦ Subtype.ext ((hρ t).symm.trans ?_)
    simp [h]
  · obtain ⟨w, hw, hli, hwb⟩ := exists_independent_sections hinj
    obtain ⟨G₀, G₁, hG⟩ := T.exists_isGram D.isSelfPairing w
    have hne {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁) : D.theta l l G₀ ≠ 0 := by
      refine (D.theta_ne_zero_iff hG hp' l).2 fun ρ hρ ↦ ?_
      have h0 := hinj (fun t ↦ ⟨∑ j, ρ t j • w j, Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (hw j)⟩) fun i s ↦ (sum_values_eq w ρ i s).symm.trans (hρ i s)
      exact funext fun t ↦ funext fun j ↦ Fintype.linearIndependent_iff.1 hli (ρ t)
        (congrArg Subtype.val (congrFun h0 t)) j
    have h0 : ∀ f g : Fin (D.n + 1) → Fin D.a, (G₀.submatrix f g).det = 0 :=
      HopfAlgebra.AffineTorsor.det_gram_submatrix_eq_zero (P := T.P₀) (v := fun j ↦ (w j).1) hG.1
    have h := D.span_minors_eq_top (hG.map_res hw) h0 (hne hG)
    have hgen : T.IsGenerating w :=
      ⟨HopfAlgebra.AffineTorsor.span_eq_top_of_minors (P := T.P₀) D.isSelfPairing hG.1 h.1,
        HopfAlgebra.AffineTorsor.span_eq_top_of_minors (P := T.P₁) D.isSelfPairing hG.2 h.2⟩
    obtain ⟨hs, hf⟩ := D.isFrame_of_theta_ne_zero hw hgen hG (hne hG)
    exact ⟨w, hs, hf, fun j ↦ (D.component_eq_self_iff.1 (hwb j)).1,
      fun j ↦ (D.component_eq_self_iff.1 (hwb j)).2, fun _ _ hG ↦ (hne hG).isUnit⟩

end BundleQuotient.Setting
