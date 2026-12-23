/-
The value of a patched orientation does not change along paths of patched operators.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Transport
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.PatchUniform

/-!
# Values of patched orientations along paths

Two pieces and wholes patched from them, in spaces of their own for every patching, run along
paths of operators, each oriented along its path.  For borders patched from framings of the pieces the orientation of the whole, multiplied by
those of the pieces and by the sign of reordering, is the same for all blocks, for all framings of
the pieces and at all times, once the patching is fine.  So a gluing of orientations has one sign
on every connected family of glued configurations, whatever the end at which it is glued.

## Main definitions

* `FloerTheory.RectangleSigns.IsPathSign`: an orientation along a path.
* `FloerTheory.RectangleSigns.HasBlocksOf`, `FloerTheory.RectangleSigns.HasBlocks`: borders of a
  piece become blocks that move continuously.
* `FloerTheory.RectangleSigns.HasValue`: the value on all fine blocks of two borders.

## Main results

* `FloerTheory.RectangleSigns.exists_value_eq`: the value at both ends of the path.
-/

open Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {U T U₁ T₁ U₂ T₂ W E X Y X' Y' ι : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup T] [Module ℝ T] [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁]
  [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup T₂] [Module ℝ T₂]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)}
  {U0₂ : Submodule ℝ U₂} {T0₂ : Submodule ℝ T₂} {Q0₂ : Set (U₂ → ℝ)}

/-- An orientation of the maps `D τ` for `0 ≤ τ ≤ 1`, compatible with transport between any two
times. -/
structure IsPathSign (U0 : Submodule ℝ U) (T0 : Submodule ℝ T) (Q0 : Set (U → ℝ))
    (D : ℝ → U → T) (o : ℝ → Border U T → ℤ) : Prop where
  eq_one_or : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ f : Border U T, f.IsFraming (D τ) U0 T0 Q0 →
    o τ f = 1 ∨ o τ f = -1
  mul_relSign : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ f g : Border U T, f.IsFraming (D τ) U0 T0 Q0 →
    g.IsFraming (D τ) U0 T0 Q0 → o τ g = o τ f * relSign (D τ) (U0 : Set U) T0 Q0 f g
  transport : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ (f g : Border U T) (σ : ℤ),
    f.IsFraming (D a) U0 T0 Q0 → g.IsFraming (D b) U0 T0 Q0 →
    TransportSign (fun t => D (a + t * (b - a))) (U0 : Set U) T0 Q0 f g σ → o b g = σ * o a f

section Blocks

variable {U T W E : ι → Type*} [∀ k, AddCommGroup (U k)] [∀ k, Module ℝ (U k)]
  [∀ k, AddCommGroup (T k)] [∀ k, Module ℝ (T k)] [∀ k, NormedAddCommGroup (W k)]
  [∀ k, NormedSpace ℝ (W k)] [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]
  {U0 : ∀ k, Submodule ℝ (U k)} {T0 : ∀ k, Submodule ℝ (T k)} {Q0 : ∀ k, Set (U k → ℝ)}

/-- Along `l`, the vectors `ψ` and equations `Q` of a border of the first piece, the latter read as
the bounded forms `ℓ`, have blocks up to every error that move continuously in time, vectors and
forms.  The spaces of the whole may change along `l`. -/
def HasBlocksOf (P : ∀ k, ℝ → Patching X X' (W k) Y Y' (E k)) (l : Filter ι)
    (R₁ : Realisation U0₁ T0₁ Q0₁ X Y) (R : ∀ k, Realisation (U0 k) (T0 k) (Q0 k) (W k) (E k))
    {m n : ℕ} (ψ : Fin m → T₁) (ℓ : Fin n → X →L[ℝ] ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ k in l, ∃ (Ψ : ℝ → Fin m → T k) (QG : ℝ → U k → Fin n → ℝ)
    (e : ℝ → Fin m → E k) (ℓG : ℝ → Fin n → W k →L[ℝ] ℝ),
    ContinuousOn e (Icc 0 1) ∧ ContinuousOn ℓG (Icc 0 1) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, (P k τ).IsBorderBlock R₁ (R k) ψ ℓ (Ψ τ) (QG τ) (ℓG τ) δ ∧
      ∀ j (h : Ψ τ j ∈ T0 k), e τ j = (R k).tgt ⟨Ψ τ j, h⟩

/-- Along `l`, every border of the first piece has blocks, for some reading of its equations. -/
def HasBlocks (P : ∀ k, ℝ → Patching X X' (W k) Y Y' (E k)) (l : Filter ι)
    (R₁ : Realisation U0₁ T0₁ Q0₁ X Y) (R : ∀ k, Realisation (U0 k) (T0 k) (Q0 k) (W k) (E k)) :
    Prop :=
  ∀ (m n : ℕ) (ψ : Fin m → T₁) (Q : U₁ → Fin n → ℝ),
    (∀ j, ψ j ∈ T0₁) → (∀ i, (fun u => Q u i) ∈ Q0₁) →
    ∃ ℓ : Fin n → X →L[ℝ] ℝ, (∀ i, ∀ u : U0₁, Q u i = ℓ i (R₁.emb u)) ∧
      HasBlocksOf P l R₁ R ψ ℓ

end Blocks

/-- The orientations of two pieces with the sign of reordering. -/
def pieceValue (o₁ : Border U₁ T₁ → ℤ) (o₂ : Border U₂ T₂ → ℤ) (f : Border U₁ T₁)
    (f' : Border U₂ T₂) : ℤ :=
  (-1) ^ (f.m * (f'.m + f'.n)) * (o₁ f * o₂ f')

/-- All blocks of `f` and `f'` up to `η` give the orientation of the whole, times those of the
pieces and the sign of reordering, the value `z`. -/
def HasValue (P : Patching X X' W Y Y' E) (R₁ : Realisation U0₁ T0₁ Q0₁ X Y)
    (R₂ : Realisation U0₂ T0₂ Q0₂ X' Y') (R : Realisation U0 T0 Q0 W E) (o : Border U T → ℤ)
    (o₁ : Border U₁ T₁ → ℤ) (o₂ : Border U₂ T₂ → ℤ) (f : Border U₁ T₁) (f' : Border U₂ T₂)
    (ℓ : Fin f.n → X →L[ℝ] ℝ) (ℓ' : Fin f'.n → X' →L[ℝ] ℝ) (η : ℝ) (z : ℤ) : Prop :=
  ∀ (Ψ : Fin f.m → T) (QG : U → Fin f.n → ℝ) (ℓG : Fin f.n → W →L[ℝ] ℝ)
    (Ψ' : Fin f'.m → T) (QG' : U → Fin f'.n → ℝ) (ℓG' : Fin f'.n → W →L[ℝ] ℝ),
    P.IsBorderBlock R₁ R f.ψ ℓ Ψ QG ℓG η → P.swap.IsBorderBlock R₂ R f'.ψ ℓ' Ψ' QG' ℓG' η →
      o (Border.append (⟨f.m, f.n, Ψ, QG, f.M⟩ : Border U T) ⟨f'.m, f'.n, Ψ', QG', f'.M⟩) *
        pieceValue o₁ o₂ f f' = z

variable {R₁ : Realisation U0₁ T0₁ Q0₁ X Y} {R₂ : Realisation U0₂ T0₂ Q0₂ X' Y'}
  {R : Realisation U0 T0 Q0 W E}

/-- A block stays one for a larger error. -/
theorem isBorderBlock_mono {P : Patching X X' W Y Y' E} {m n : ℕ} {ψ : Fin m → T₁}
    {ℓ : Fin n → X →L[ℝ] ℝ} {Ψ : Fin m → T} {QG : U → Fin n → ℝ} {ℓG : Fin n → W →L[ℝ] ℝ}
    {δ δ' : ℝ} (h : P.IsBorderBlock R₁ R ψ ℓ Ψ QG ℓG δ) (hδ : δ ≤ δ') :
    P.IsBorderBlock R₁ R ψ ℓ Ψ QG ℓG δ' :=
  ⟨h.mem, h.mem_whole, h.mem_forms, h.forms_eq,
    ⟨fun j => (h.block.vec_cut j).trans hδ, fun j => (h.block.vec_res j).trans hδ,
      fun j => (h.block.vec_other j).trans hδ, h.block.form_cut, h.block.form_other,
      h.block.form_res⟩⟩

section Path

variable {Uv Tv Wv Ev : ι → Type*} [∀ k, AddCommGroup (Uv k)] [∀ k, Module ℝ (Uv k)]
  [∀ k, AddCommGroup (Tv k)] [∀ k, Module ℝ (Tv k)] [∀ k, NormedAddCommGroup (Wv k)]
  [∀ k, NormedSpace ℝ (Wv k)] [∀ k, NormedAddCommGroup (Ev k)] [∀ k, NormedSpace ℝ (Ev k)]
  [∀ k, CompleteSpace (Wv k)] [∀ k, CompleteSpace (Ev k)] [CompleteSpace X] [CompleteSpace Y]
  [CompleteSpace X'] [CompleteSpace Y'] {V0 : ∀ k, Submodule ℝ (Uv k)}
  {S0 : ∀ k, Submodule ℝ (Tv k)} {G0 : ∀ k, Set (Uv k → ℝ)}
  {Rv : ∀ k, Realisation (V0 k) (S0 k) (G0 k) (Wv k) (Ev k)}
  {P : ∀ k, ℝ → Patching X X' (Wv k) Y Y' (Ev k)} {l : Filter ι}
  {c : ℝ} {D₁ : ℝ → U₁ → T₁} {L₁ : ℝ → X →L[ℝ] Y} {D₂ : ℝ → U₂ → T₂} {L₂ : ℝ → X' →L[ℝ] Y'}
  {D : ∀ k, ℝ → Uv k → Tv k} {L : ∀ k, ℝ → Wv k →L[ℝ] Ev k} {o₁ : ℝ → Border U₁ T₁ → ℤ}
  {o₂ : ℝ → Border U₂ T₂ → ℤ} {o : ∀ k, ℝ → Border (Uv k) (Tv k) → ℤ}

omit [AddCommGroup U₂] [AddCommGroup T₂] in
/-- The bordered extensions of framed maps of a compact family have bounded inverses. -/
theorem exists_bordered_bound {K : Set ℝ} (hK : IsCompact K)
    (hR₁ : ∀ τ ∈ K, R₁.Realises (D₁ τ) (L₁ τ) ∧ IsFredholm (L₁ τ)) (hc₁ : ContinuousOn L₁ K)
    {u : Border U₁ T₁} (hψ : ∀ j, u.ψ j ∈ T0₁) (hQ : ∀ i, (fun x => u.Q x i) ∈ Q0₁)
    {ℓ : Fin u.n → X →L[ℝ] ℝ} (hℓ : ∀ i, ∀ x : U0₁, u.Q x i = ℓ i (R₁.emb x))
    (hu : ∀ τ ∈ K, u.IsFraming (D₁ τ) U0₁ T0₁ Q0₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ K, ∃ a : (X × (Fin u.m → ℝ)) ≃L[ℝ] Y × (Fin u.n → ℝ),
      (∀ x, a x = bordered (L₁ τ) (fun j => R₁.tgt ⟨u.ψ j, hψ j⟩) ℓ u.M x) ∧
        ‖(a.symm : Y × (Fin u.n → ℝ) →L[ℝ] X × (Fin u.m → ℝ))‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_bijective hK
    ((continuous_bordered (fun j => R₁.tgt ⟨u.ψ j, hψ j⟩) ℓ u.M).comp_continuousOn hc₁)
    fun τ hτ => (R₁.isFraming_iff (hR₁ τ hτ).1 (hR₁ τ hτ).2 u hψ hQ ℓ hℓ).1 (hu τ hτ)
  refine ⟨C, hC0, fun τ hτ => ?_⟩
  obtain ⟨a, ha⟩ := exists_equiv_of_isFraming R₁ (hR₁ τ hτ).1 (hR₁ τ hτ).2 (hu τ hτ) hℓ
  refine ⟨a, ha, ContinuousLinearMap.opNorm_le_bound _ hC0 fun y => ?_⟩
  have h := hC τ hτ (a.symm y)
  rwa [Function.comp_apply, ← ha, a.apply_symm_apply] at h

omit [∀ k, CompleteSpace (Wv k)] [∀ k, CompleteSpace (Ev k)] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X']
  [CompleteSpace Y'] in
/-- Values shared with a middle configuration that has blocks agree. -/
theorem exists_value_trans {a b d : ℝ} {f : Border U₁ T₁} {f' : Border U₂ T₂} {g : Border U₁ T₁}
    {g' : Border U₂ T₂} {h : Border U₁ T₁} {h' : Border U₂ T₂} (hb : b ∈ Icc (0 : ℝ) 1)
    {ℓf : Fin f.n → X →L[ℝ] ℝ} {ℓf' : Fin f'.n → X' →L[ℝ] ℝ} {ℓg : Fin g.n → X →L[ℝ] ℝ}
    {ℓg' : Fin g'.n → X' →L[ℝ] ℝ} {ℓh : Fin h.n → X →L[ℝ] ℝ} {ℓh' : Fin h'.n → X' →L[ℝ] ℝ}
    (hB : HasBlocksOf P l R₁ Rv g.ψ ℓg)
    (hB' : HasBlocksOf (fun k τ => (P k τ).swap) l R₂ Rv g'.ψ ℓg')
    (H₁ : ∃ η > 0, ∀ᶠ k in l, ∃ z : ℤ,
      HasValue (P k a) R₁ R₂ (Rv k) (o k a) (o₁ a) (o₂ a) f f' ℓf ℓf' η z ∧
      HasValue (P k b) R₁ R₂ (Rv k) (o k b) (o₁ b) (o₂ b) g g' ℓg ℓg' η z)
    (H₂ : ∃ η > 0, ∀ᶠ k in l, ∃ z : ℤ,
      HasValue (P k b) R₁ R₂ (Rv k) (o k b) (o₁ b) (o₂ b) g g' ℓg ℓg' η z ∧
      HasValue (P k d) R₁ R₂ (Rv k) (o k d) (o₁ d) (o₂ d) h h' ℓh ℓh' η z) :
    ∃ η > 0, ∀ᶠ k in l, ∃ z : ℤ,
      HasValue (P k a) R₁ R₂ (Rv k) (o k a) (o₁ a) (o₂ a) f f' ℓf ℓf' η z ∧
      HasValue (P k d) R₁ R₂ (Rv k) (o k d) (o₁ d) (o₂ d) h h' ℓh ℓh' η z := by
  obtain ⟨η₁, hη₁, H₁⟩ := H₁
  obtain ⟨η₂, hη₂, H₂⟩ := H₂
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  filter_upwards [H₁, H₂,
    hB _ (lt_min hη₁ hη₂), hB' _ (lt_min hη₁ hη₂)]
    with k ⟨z, za, zb⟩ ⟨z', zb', zd⟩ ⟨Ψ, QG, _, ℓG, _, _, hblk⟩ ⟨Ψ', QG', _, ℓG', _, _, hblk'⟩
  have e : z = z' :=
    (zb _ _ _ _ _ _ (isBorderBlock_mono (hblk b hb).1 (min_le_left _ _))
      (isBorderBlock_mono (hblk' b hb).1 (min_le_left _ _))).symm.trans
    (zb' _ _ _ _ _ _ (isBorderBlock_mono (hblk b hb).1 (min_le_right _ _))
      (isBorderBlock_mono (hblk' b hb).1 (min_le_right _ _)))
  refine ⟨z, fun _ _ _ _ _ _ u v => za _ _ _ _ _ _ (isBorderBlock_mono u (min_le_left _ _))
    (isBorderBlock_mono v (min_le_left _ _)), fun _ _ _ _ _ _ u v => e ▸ zd _ _ _ _ _ _
    (isBorderBlock_mono u (min_le_right _ _)) (isBorderBlock_mono v (min_le_right _ _))⟩

variable
  (hR₁ : ∀ τ ∈ Icc (0 : ℝ) 1, R₁.Realises (D₁ τ) (L₁ τ) ∧ IsFredholm (L₁ τ))
  (hc₁ : ContinuousOn L₁ (Icc 0 1))
  (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, R₂.Realises (D₂ τ) (L₂ τ) ∧ IsFredholm (L₂ τ))
  (hc₂ : ContinuousOn L₂ (Icc 0 1))
  (hR : ∀ᶠ k in l, (∀ τ ∈ Icc (0 : ℝ) 1, (Rv k).Realises (D k τ) (L k τ) ∧ IsFredholm (L k τ)) ∧
    ContinuousOn (L k) (Icc 0 1) ∧ IsPathSign (V0 k) (S0 k) (G0 k) (D k) (o k))
  (hP : ∀ ε > 0, ∀ᶠ k in l, ∀ τ ∈ Icc (0 : ℝ) 1,
    (P k τ).IsPatched (L k τ) (L₁ τ) (L₂ τ) c ε)

include hR₁ hc₁ hR₂ hc₂ hR hP

/-- **Fine blocks of framings frame.** -/
theorem exists_append_isFraming {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ Icc 0 1)
    {f : Border U₁ T₁} {f' : Border U₂ T₂}
    (hf : ∀ τ ∈ K, f.IsFraming (D₁ τ) U0₁ T0₁ Q0₁) (hf' : ∀ τ ∈ K, f'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂)
    {ℓ : Fin f.n → X →L[ℝ] ℝ} {ℓ' : Fin f'.n → X' →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0₁, f.Q u i = ℓ i (R₁.emb u))
    (hℓ' : ∀ i, ∀ u : U0₂, f'.Q u i = ℓ' i (R₂.emb u)) :
    ∃ η > 0, ∀ᶠ k in l, ∀ τ ∈ K, ∀ (Ψ : Fin f.m → Tv k) (QG : Uv k → Fin f.n → ℝ)
      (ℓG : Fin f.n → Wv k →L[ℝ] ℝ) (Ψ' : Fin f'.m → Tv k) (QG' : Uv k → Fin f'.n → ℝ)
      (ℓG' : Fin f'.n → Wv k →L[ℝ] ℝ), (P k τ).IsBorderBlock R₁ (Rv k) f.ψ ℓ Ψ QG ℓG η →
      (P k τ).swap.IsBorderBlock R₂ (Rv k) f'.ψ ℓ' Ψ' QG' ℓG' η →
      (Border.append (⟨f.m, f.n, Ψ, QG, f.M⟩ : Border (Uv k) (Tv k))
        ⟨f'.m, f'.n, Ψ', QG', f'.M⟩).IsFraming (D k τ) (V0 k) (S0 k) (G0 k) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · exact ⟨1, one_pos, Eventually.of_forall fun k τ hτ => hτ.elim⟩
  obtain ⟨C, hC0, hC⟩ := exists_bordered_bound hK (fun τ hτ => hR₁ τ (hKI hτ)) (hc₁.mono hKI)
    (hf τ₀ hτ₀).1 (hf τ₀ hτ₀).2.1 hℓ hf
  obtain ⟨C', -, hC'⟩ := exists_bordered_bound hK (fun τ hτ => hR₂ τ (hKI hτ)) (hc₂.mono hKI)
    (hf' τ₀ hτ₀).1 (hf' τ₀ hτ₀).2.1 hℓ' hf'
  set M₀ := max C C'
  have hM₀ : 0 ≤ M₀ := hC0.trans (le_max_left _ _)
  obtain ⟨η, hη, hsmall⟩ := exists_pos_forall_mul_lt
    (K := 2 * |c| * M₀ * (1 + (f.m : ℝ) + f'.m)) (by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨η, hη, ?_⟩
  filter_upwards [hR, hP η hη] with k hk hPk τ hτ Ψ QG ℓG Ψ' QG' ℓG' hb hb'
  obtain ⟨a, ha, han⟩ := hC τ hτ
  obtain ⟨a', ha', han'⟩ := hC' τ hτ
  refine Patching.isFraming_append (Rv k) (hk.1 τ (hKI hτ)).1 (hk.1 τ (hKI hτ)).2 (hPk τ (hKI hτ))
    ⟨f.m, f.n, Ψ, QG, f.M⟩ ⟨f'.m, f'.n, Ψ', QG', f'.M⟩ hb.mem_whole hb'.mem_whole hb.mem_forms
    hb'.mem_forms hb.forms_eq hb'.forms_eq hb.block hb'.block a a' ha ha'
    (han.trans (le_max_left _ _)) (han'.trans (le_max_right _ _)) hη.le hη.le ?_
  have h1 : (0 : ℝ) ≤ c := zero_le_one.trans (hPk τ (hKI hτ)).one_le
  have h2 := hsmall η le_rfl
  rw [abs_of_nonneg h1] at h2
  calc 2 * c * M₀ * (η + ((f.m : ℝ) + f'.m) * η)
      = 2 * c * M₀ * (1 + (f.m : ℝ) + f'.m) * η := by ring
    _ ≤ 1 / 2 := h2.le

variable (hQ0 : ∀ k, (fun _ => (0 : ℝ)) ∈ G0 k) (hQ0₁ : (fun _ => (0 : ℝ)) ∈ Q0₁)
  (hQ0₂ : (fun _ => (0 : ℝ)) ∈ Q0₂)
  (ho₁ : IsPathSign U0₁ T0₁ Q0₁ D₁ o₁) (ho₂ : IsPathSign U0₂ T0₂ Q0₂ D₂ o₂)

include hQ0 hQ0₁ hQ0₂ ho₁ ho₂

/-- **At one time all fine blocks of all framings have one value.** -/
theorem exists_value_eq_point {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {f g : Border U₁ T₁} {f' g' : Border U₂ T₂}
    (hf : f.IsFraming (D₁ τ) U0₁ T0₁ Q0₁) (hg : g.IsFraming (D₁ τ) U0₁ T0₁ Q0₁)
    (hf' : f'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂) (hg' : g'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂)
    {ℓf : Fin f.n → X →L[ℝ] ℝ} {ℓg : Fin g.n → X →L[ℝ] ℝ}
    {ℓf' : Fin f'.n → X' →L[ℝ] ℝ} {ℓg' : Fin g'.n → X' →L[ℝ] ℝ}
    (hℓf : ∀ i, ∀ u : U0₁, f.Q u i = ℓf i (R₁.emb u))
    (hℓg : ∀ i, ∀ u : U0₁, g.Q u i = ℓg i (R₁.emb u))
    (hℓf' : ∀ i, ∀ u : U0₂, f'.Q u i = ℓf' i (R₂.emb u))
    (hℓg' : ∀ i, ∀ u : U0₂, g'.Q u i = ℓg' i (R₂.emb u)) :
    ∃ η > 0, ∀ᶠ k in l, ∀ (Ψ : Fin f.m → Tv k) (QG : Uv k → Fin f.n → ℝ)
      (ℓG : Fin f.n → Wv k →L[ℝ] ℝ) (Ψ' : Fin f'.m → Tv k) (QG' : Uv k → Fin f'.n → ℝ)
      (ℓG' : Fin f'.n → Wv k →L[ℝ] ℝ), (P k τ).IsBorderBlock R₁ (Rv k) f.ψ ℓf Ψ QG ℓG η →
      (P k τ).swap.IsBorderBlock R₂ (Rv k) f'.ψ ℓf' Ψ' QG' ℓG' η →
      HasValue (P k τ) R₁ R₂ (Rv k) (o k τ) (o₁ τ) (o₂ τ) g g' ℓg ℓg' η
        (o k τ (Border.append (⟨f.m, f.n, Ψ, QG, f.M⟩ : Border (Uv k) (Tv k))
          ⟨f'.m, f'.n, Ψ', QG', f'.M⟩) * pieceValue (o₁ τ) (o₂ τ) f f') := by
  have hsub : ({τ} : Set ℝ) ⊆ Icc 0 1 := singleton_subset_iff.2 hτ
  obtain ⟨η₁, hη₁, hF⟩ := exists_append_isFraming hR₁ hc₁ hR₂ hc₂ hR hP isCompact_singleton hsub
    (f := f) (f' := f') (by rintro _ rfl; exact hf) (by rintro _ rfl; exact hf') hℓf hℓf'
  obtain ⟨η₂, hη₂, hG⟩ := exists_append_isFraming hR₁ hc₁ hR₂ hc₂ hR hP isCompact_singleton hsub
    (f := g) (f' := g') (by rintro _ rfl; exact hg) (by rintro _ rfl; exact hg') hℓg hℓg'
  obtain ⟨η₀, hη₀, hrel⟩ := exists_relSign_append_uniform hQ0₁ hQ0₂ (hR₁ τ hτ).1
    (hR₁ τ hτ).2 (hR₂ τ hτ).1 (hR₂ τ hτ).2 hf hg hf' hg' hℓf hℓg hℓf' hℓg' c
  set η := min η₀ (min η₁ η₂)
  have hη : 0 < η := lt_min hη₀ (lt_min hη₁ hη₂)
  refine ⟨η, hη, ?_⟩
  filter_upwards [hR, hF, hG, hP η hη] with k hk hFk hGk hPk Ψ QG ℓG Ψ' QG' ℓG' hb hb'
    Φ PG mG Φ' PG' mG' hd hd'
  have le₁ : η ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have le₂ : η ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hfr := hFk τ rfl _ _ _ _ _ _ (isBorderBlock_mono hb le₁) (isBorderBlock_mono hb' le₁)
  have hgr := hGk τ rfl _ _ _ _ _ _ (isBorderBlock_mono hd le₂) (isBorderBlock_mono hd' le₂)
  have e := hrel _ _ _ _ _ _ _ (Rv k) (hQ0 k) (P k τ) _ _ η η (hk.1 τ hτ).1 (hk.1 τ hτ).2
    (hPk τ hτ) hη.le (min_le_left _ _) hη.le
    (min_le_left _ _) _ _ _ _ _ _ _ _ _ _ _ _ hb hd hb' hd'
  rw [hk.2.2.mul_relSign τ hτ _ _ hfr hgr, e, pieceValue, pieceValue,
    ho₁.mul_relSign τ hτ f g hf hg, ho₂.mul_relSign τ hτ f' g' hf' hg']
  have hpar : (-1 : ℤ) ^ (f'.m + f'.n) = (-1) ^ (g'.m + g'.n) := by
    have h := Border.IsFraming.index_eq (hR₂ τ hτ).1.isLinearMap hf' hg'
    rw [neg_one_pow_eq_pow_mod_two, show (f'.m + f'.n) % 2 = (g'.m + g'.n) % 2 by omega,
      ← neg_one_pow_eq_pow_mod_two]
  have hord : (-1 : ℤ) ^ (g.m * (g'.m + g'.n)) = (-1) ^ (g.m * (f'.m + f'.n)) := by
    rw [mul_comm g.m, pow_mul, ← hpar, ← pow_mul, mul_comm]
  have hr₁ : IsUnit (relSign (D₁ τ) (U0₁ : Set U₁) T0₁ Q0₁ f g) := by
    have h := ho₁.mul_relSign τ hτ f g hf hg
    rcases ho₁.eq_one_or τ hτ f hf with ef | ef <;> rcases ho₁.eq_one_or τ hτ g hg with eg | eg <;>
      rw [ef, eg] at h <;> exact Int.isUnit_iff.2 (by omega)
  have hr₂ : IsUnit (relSign (D₂ τ) (U0₂ : Set U₂) T0₂ Q0₂ f' g') := by
    have h := ho₂.mul_relSign τ hτ f' g' hf' hg'
    rcases ho₂.eq_one_or τ hτ f' hf' with ef | ef <;>
      rcases ho₂.eq_one_or τ hτ g' hg' with eg | eg <;>
      rw [ef, eg] at h <;> exact Int.isUnit_iff.2 (by omega)
  rw [hord, add_mul, pow_add]
  rcases Int.isUnit_iff.1 hr₁ with e₁ | e₁ <;> rcases Int.isUnit_iff.1 hr₂ with e₂ | e₂ <;>
    rcases neg_one_pow_eq_or ℤ (g.m * (f'.m + f'.n)) with e₃ | e₃ <;>
    rw [e₁, e₂, e₃] <;> ring

/-- Blocks of a configuration and any framings at its time share a value. -/
theorem exists_value_eq_of_blocks {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {f g : Border U₁ T₁} {f' g' : Border U₂ T₂}
    (hf : f.IsFraming (D₁ τ) U0₁ T0₁ Q0₁) (hg : g.IsFraming (D₁ τ) U0₁ T0₁ Q0₁)
    (hf' : f'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂) (hg' : g'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂)
    {ℓf : Fin f.n → X →L[ℝ] ℝ} {ℓg : Fin g.n → X →L[ℝ] ℝ}
    {ℓf' : Fin f'.n → X' →L[ℝ] ℝ} {ℓg' : Fin g'.n → X' →L[ℝ] ℝ}
    (hℓf : ∀ i, ∀ u : U0₁, f.Q u i = ℓf i (R₁.emb u))
    (hℓg : ∀ i, ∀ u : U0₁, g.Q u i = ℓg i (R₁.emb u))
    (hℓf' : ∀ i, ∀ u : U0₂, f'.Q u i = ℓf' i (R₂.emb u))
    (hℓg' : ∀ i, ∀ u : U0₂, g'.Q u i = ℓg' i (R₂.emb u))
    (hBf : HasBlocksOf P l R₁ Rv f.ψ ℓf)
    (hBf' : HasBlocksOf (fun k τ => (P k τ).swap) l R₂ Rv f'.ψ ℓf') :
    ∃ η > 0, ∀ᶠ k in l, ∃ z : ℤ,
      HasValue (P k τ) R₁ R₂ (Rv k) (o k τ) (o₁ τ) (o₂ τ) f f' ℓf ℓf' η z ∧
      HasValue (P k τ) R₁ R₂ (Rv k) (o k τ) (o₁ τ) (o₂ τ) g g' ℓg ℓg' η z := by
  obtain ⟨η₁, hη₁, H₁⟩ := exists_value_eq_point hR₁ hc₁ hR₂ hc₂ hR hP hQ0 hQ0₁ hQ0₂ ho₁ ho₂ hτ
    hf hf hf' hf' hℓf hℓf hℓf' hℓf'
  obtain ⟨η₂, hη₂, H₂⟩ := exists_value_eq_point hR₁ hc₁ hR₂ hc₂ hR hP hQ0 hQ0₁ hQ0₂ ho₁ ho₂ hτ
    hf hg hf' hg' hℓf hℓg hℓf' hℓg'
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  filter_upwards [H₁, H₂, hBf _ (lt_min hη₁ hη₂), hBf' _ (lt_min hη₁ hη₂)]
    with k K₁ K₂ ⟨Ψ, QG, _, ℓG, _, _, hblk⟩ ⟨Ψ', QG', _, ℓG', _, _, hblk'⟩
  exact ⟨_, fun _ _ _ _ _ _ p q => K₁ _ _ _ _ _ _
    (isBorderBlock_mono (hblk τ hτ).1 (min_le_left _ _))
    (isBorderBlock_mono (hblk' τ hτ).1 (min_le_left _ _)) _ _ _ _ _ _
    (isBorderBlock_mono p (min_le_left _ _)) (isBorderBlock_mono q (min_le_left _ _)),
    fun _ _ _ _ _ _ p q => K₂ _ _ _ _ _ _
    (isBorderBlock_mono (hblk τ hτ).1 (min_le_right _ _))
    (isBorderBlock_mono (hblk' τ hτ).1 (min_le_right _ _)) _ _ _ _ _ _
    (isBorderBlock_mono p (min_le_right _ _)) (isBorderBlock_mono q (min_le_right _ _))⟩

/-- Between two times that the same framings frame. -/
theorem exists_value_eq_segment {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    {f : Border U₁ T₁} {f' : Border U₂ T₂}
    (hf : ∀ τ ∈ uIcc a b, f.IsFraming (D₁ τ) U0₁ T0₁ Q0₁)
    (hf' : ∀ τ ∈ uIcc a b, f'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂)
    {ℓ : Fin f.n → X →L[ℝ] ℝ} {ℓ' : Fin f'.n → X' →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0₁, f.Q u i = ℓ i (R₁.emb u))
    (hℓ' : ∀ i, ∀ u : U0₂, f'.Q u i = ℓ' i (R₂.emb u))
    (hB : HasBlocksOf P l R₁ Rv f.ψ ℓ)
    (hB' : HasBlocksOf (fun k τ => (P k τ).swap) l R₂ Rv f'.ψ ℓ') :
    ∃ η > 0, ∀ᶠ k in l, ∃ z : ℤ,
      HasValue (P k a) R₁ R₂ (Rv k) (o k a) (o₁ a) (o₂ a) f f' ℓ ℓ' η z ∧
      HasValue (P k b) R₁ R₂ (Rv k) (o k b) (o₁ b) (o₂ b) f f' ℓ ℓ' η z := by
  have hsub : uIcc a b ⊆ Icc 0 1 := ordConnected_Icc.uIcc_subset ha hb
  obtain ⟨η₁, hη₁, hF⟩ := exists_append_isFraming hR₁ hc₁ hR₂ hc₂ hR hP isCompact_uIcc hsub hf hf'
    hℓ hℓ'
  obtain ⟨η₂, hη₂, hA⟩ := exists_value_eq_point hR₁ hc₁ hR₂ hc₂ hR hP hQ0 hQ0₁ hQ0₂ ho₁ ho₂ ha
    (hf a left_mem_uIcc) (hf a left_mem_uIcc) (hf' a left_mem_uIcc) (hf' a left_mem_uIcc)
    hℓ hℓ hℓ' hℓ'
  obtain ⟨η₃, hη₃, hA'⟩ := exists_value_eq_point hR₁ hc₁ hR₂ hc₂ hR hP hQ0 hQ0₁ hQ0₂ ho₁ ho₂ hb
    (hf b right_mem_uIcc) (hf b right_mem_uIcc) (hf' b right_mem_uIcc) (hf' b right_mem_uIcc)
    hℓ hℓ hℓ' hℓ'
  set η := min η₁ (min η₂ η₃)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  refine ⟨η, hη, ?_⟩
  have hγ : MapsTo (fun t : ℝ => a + t * (b - a)) (Icc 0 1) (uIcc a b) := fun t ht => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · rw [uIcc_of_ge h]
      exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hγc : ContinuousOn (fun t : ℝ => a + t * (b - a)) (Icc 0 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hγI : MapsTo (fun t : ℝ => a + t * (b - a)) (Icc 0 1) (Icc (0 : ℝ) 1) :=
    fun t ht => hsub (hγ ht)
  have e₁ : o₁ b f = o₁ a f := by
    have := ho₁.transport a ha b hb f f 1 (hf a left_mem_uIcc) (hf b right_mem_uIcc)
      (transportSign_of_framing R₁ (fun t ht => (hR₁ _ (hγI ht)).1)
        (fun t ht => (hR₁ _ (hγI ht)).2) (hc₁.comp hγc hγI) fun t ht => hf _ (hγ ht))
    rwa [one_mul] at this
  have e₂ : o₂ b f' = o₂ a f' := by
    have := ho₂.transport a ha b hb f' f' 1 (hf' a left_mem_uIcc) (hf' b right_mem_uIcc)
      (transportSign_of_framing R₂ (fun t ht => (hR₂ _ (hγI ht)).1)
        (fun t ht => (hR₂ _ (hγI ht)).2) (hc₂.comp hγc hγI) fun t ht => hf' _ (hγ ht))
    rwa [one_mul] at this
  filter_upwards [hR, hF, hA, hA',
    hB η hη, hB' η hη]
    with k hk hFk hAk hAk' ⟨Ψ, QG, e, ℓG, he, hℓGc, hblk⟩ ⟨Ψ', QG', e', ℓG', he', hℓGc', hblk'⟩
  have le₁ : η ≤ η₁ := min_le_left _ _
  have le₂ : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have le₃ : η ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
  set G : ℝ → Border (Uv k) (Tv k) := fun τ =>
    Border.append (⟨f.m, f.n, Ψ τ, QG τ, f.M⟩ : Border (Uv k) (Tv k)) ⟨f'.m, f'.n, Ψ' τ, QG' τ, f'.M⟩
  have hfr : ∀ τ ∈ uIcc a b, (G τ).IsFraming (D k τ) (V0 k) (S0 k) (G0 k) := fun τ hτ =>
    hFk τ hτ _ _ _ _ _ _ (isBorderBlock_mono (hblk τ (hsub hτ)).1 le₁)
      (isBorderBlock_mono (hblk' τ (hsub hτ)).1 le₁)
  have hG : TransportSign (fun t => D k (a + t * (b - a))) (V0 k : Set (Uv k)) (S0 k) (G0 k) (G a) (G b) 1 := by
    have key := (Rv k).transportSign_of_varying (Dt := fun t => D k (a + t * (b - a)))
      (Lt := fun t => L k (a + t * (b - a)))
      (ψ := fun t => Fin.append (Ψ (a + t * (b - a))) (Ψ' (a + t * (b - a))))
      (Q := fun t u => Fin.append (QG (a + t * (b - a)) u) (QG' (a + t * (b - a)) u))
      (M := fun _ => (G a).M)
      (eψ := fun t => Fin.append (e (a + t * (b - a))) (e' (a + t * (b - a))))
      (ℓ := fun t => Fin.append (ℓG (a + t * (b - a))) (ℓG' (a + t * (b - a))))
      (fun t ht => (hk.1 _ (hγI ht)).1) (fun t ht => (hk.1 _ (hγI ht)).2) (hk.2.1.comp hγc hγI)
      (fun t ht => hfr _ (hγ ht)) (fun t ht j h => ?_) (continuousOn_pi.2 fun j => ?_)
      (fun t ht i u => ?_) (continuousOn_pi.2 fun i => ?_) continuousOn_const
    · simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
      exact key
    · induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at h ⊢
        exact (hblk _ (hγI ht)).2 j h
      | right j =>
        simp only [Fin.append_right] at h ⊢
        exact (hblk' _ (hγI ht)).2 j h
    · induction j using Fin.addCases with
      | left j => simpa [Function.comp_def] using (continuousOn_pi.1 he j).comp hγc hγI
      | right j => simpa [Function.comp_def] using (continuousOn_pi.1 he' j).comp hγc hγI
    · induction i using Fin.addCases with
      | left i => simpa using (hblk _ (hγI ht)).1.forms_eq i u
      | right i => simpa using (hblk' _ (hγI ht)).1.forms_eq i u
    · induction i using Fin.addCases with
      | left i => simpa [Function.comp_def] using (continuousOn_pi.1 hℓGc i).comp hγc hγI
      | right i => simpa [Function.comp_def] using (continuousOn_pi.1 hℓGc' i).comp hγc hγI
  have eG : o k b (G b) = o k a (G a) := by
    have := hk.2.2.transport a ha b hb (G a) (G b) 1 (hfr a left_mem_uIcc) (hfr b right_mem_uIcc) hG
    rwa [one_mul] at this
  have va := hAk _ _ _ _ _ _ (isBorderBlock_mono (hblk a ha).1 le₂)
    (isBorderBlock_mono (hblk' a ha).1 le₂)
  have vb := hAk' _ _ _ _ _ _ (isBorderBlock_mono (hblk b hb).1 le₃)
    (isBorderBlock_mono (hblk' b hb).1 le₃)
  refine ⟨o k a (G a) * pieceValue (o₁ a) (o₂ a) f f', fun _ _ _ _ _ _ h h' =>
    va _ _ _ _ _ _ (isBorderBlock_mono h le₂) (isBorderBlock_mono h' le₂), fun _ _ _ _ _ _ h h' => ?_⟩
  rw [vb _ _ _ _ _ _ (isBorderBlock_mono h le₃) (isBorderBlock_mono h' le₃)]
  show o k b (G b) * _ = _
  rw [eG, pieceValue, pieceValue, e₁, e₂]

/-- **The value does not change along the path.** For framings of the pieces at both ends of the
path there is an error below which, eventually, all blocks at both ends have one value. -/
theorem exists_value_eq (hB : HasBlocks P l R₁ Rv)
    (hB' : HasBlocks (fun k τ => (P k τ).swap) l R₂ Rv) {f b : Border U₁ T₁} {f' b' : Border U₂ T₂}
    (hf : f.IsFraming (D₁ 0) U0₁ T0₁ Q0₁) (hb : b.IsFraming (D₁ 1) U0₁ T0₁ Q0₁)
    (hf' : f'.IsFraming (D₂ 0) U0₂ T0₂ Q0₂) (hb' : b'.IsFraming (D₂ 1) U0₂ T0₂ Q0₂)
    {ℓf : Fin f.n → X →L[ℝ] ℝ} {ℓb : Fin b.n → X →L[ℝ] ℝ}
    {ℓf' : Fin f'.n → X' →L[ℝ] ℝ} {ℓb' : Fin b'.n → X' →L[ℝ] ℝ}
    (hℓf : ∀ i, ∀ u : U0₁, f.Q u i = ℓf i (R₁.emb u))
    (hℓb : ∀ i, ∀ u : U0₁, b.Q u i = ℓb i (R₁.emb u))
    (hℓf' : ∀ i, ∀ u : U0₂, f'.Q u i = ℓf' i (R₂.emb u))
    (hℓb' : ∀ i, ∀ u : U0₂, b'.Q u i = ℓb' i (R₂.emb u)) :
    ∃ η > 0, ∀ᶠ k in l, ∃ z : ℤ,
      HasValue (P k 0) R₁ R₂ (Rv k) (o k 0) (o₁ 0) (o₂ 0) f f' ℓf ℓf' η z ∧
      HasValue (P k 1) R₁ R₂ (Rv k) (o k 1) (o₁ 1) (o₂ 1) b b' ℓb ℓb' η z := by
  let Rel : ℝ → ℝ → Prop := fun s t => ∀ (u : Border U₁ T₁) (u' : Border U₂ T₂)
    (v : Border U₁ T₁) (v' : Border U₂ T₂) ℓu ℓu' ℓv ℓv',
    u.IsFraming (D₁ s) U0₁ T0₁ Q0₁ → u'.IsFraming (D₂ s) U0₂ T0₂ Q0₂ →
    v.IsFraming (D₁ t) U0₁ T0₁ Q0₁ → v'.IsFraming (D₂ t) U0₂ T0₂ Q0₂ →
    (∀ i, ∀ x : U0₁, u.Q x i = ℓu i (R₁.emb x)) → (∀ i, ∀ x : U0₂, u'.Q x i = ℓu' i (R₂.emb x)) →
    (∀ i, ∀ x : U0₁, v.Q x i = ℓv i (R₁.emb x)) → (∀ i, ∀ x : U0₂, v'.Q x i = ℓv' i (R₂.emb x)) →
      ∃ η > 0, ∀ᶠ k in l, ∃ z : ℤ,
        HasValue (P k s) R₁ R₂ (Rv k) (o k s) (o₁ s) (o₂ s) u u' ℓu ℓu' η z ∧
        HasValue (P k t) R₁ R₂ (Rv k) (o k t) (o₁ t) (o₂ t) v v' ℓv ℓv' η z
  have hsymm : ∀ s t, Rel s t → Rel t s := fun s t h u u' v v' _ _ _ _ h₁ h₂ h₃ h₄ a₁ a₂ a₃ a₄ => by
    obtain ⟨η, hη, H⟩ := h v v' u u' _ _ _ _ h₃ h₄ h₁ h₂ a₃ a₄ a₁ a₂
    exact ⟨η, hη, H.mono fun k ⟨z, z₁, z₂⟩ => ⟨z, z₂, z₁⟩⟩
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (g : Border U₁ T₁) (g' : Border U₂ T₂)
      (ℓg : Fin g.n → X →L[ℝ] ℝ) (ℓg' : Fin g'.n → X' →L[ℝ] ℝ), g.IsFraming (D₁ s) U0₁ T0₁ Q0₁ ∧
      g'.IsFraming (D₂ s) U0₂ T0₂ Q0₂ ∧ (∀ i, ∀ x : U0₁, g.Q x i = ℓg i (R₁.emb x)) ∧
      (∀ i, ∀ x : U0₂, g'.Q x i = ℓg' i (R₂.emb x)) ∧ HasBlocksOf P l R₁ Rv g.ψ ℓg ∧
      HasBlocksOf (fun k τ => (P k τ).swap) l R₂ Rv g'.ψ ℓg' := fun s hs => by
    obtain ⟨g, hg⟩ := R₁.exists_framing (hR₁ s hs).1 (hR₁ s hs).2
    obtain ⟨g', hg'⟩ := R₂.exists_framing (hR₂ s hs).1 (hR₂ s hs).2
    obtain ⟨ℓg, hℓg, hg₂⟩ := hB g.m g.n g.ψ g.Q hg.1 hg.2.1
    obtain ⟨ℓg', hℓg', hg₂'⟩ := hB' g'.m g'.n g'.ψ g'.Q hg'.1 hg'.2.1
    exact ⟨g, g', ℓg, ℓg', hg, hg', hℓg, hℓg', hg₂, hg₂'⟩
  have htrans : ∀ r s t, r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      Rel r s → Rel s t → Rel r t := by
    intro r s t _ hs _ h h' u u' v v' _ _ _ _ h₁ h₂ h₃ h₄ a₁ a₂ a₃ a₄
    obtain ⟨g, g', ℓg, ℓg', hg, hg', hℓg, hℓg', hBg, hBg'⟩ := hmid s hs
    exact exists_value_trans hs hBg hBg'
      (h u u' g g' _ _ _ _ h₁ h₂ hg hg' a₁ a₂ hℓg hℓg')
      (h' g g' v v' _ _ _ _ hg hg' h₃ h₄ hℓg hℓg' a₃ a₄)
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, Rel s t := by
    intro s hs
    obtain ⟨g, g', ℓg, ℓg', hg, hg', hℓg, hℓg', hBg, hBg'⟩ := hmid s hs
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((R₁.eventually_isFraming (fun τ hτ => (hR₁ τ hτ).1) (fun τ hτ => (hR₁ τ hτ).2) hc₁ hs
        hg).and (R₂.eventually_isFraming (fun τ hτ => (hR₂ τ hτ).1) (fun τ hτ => (hR₂ τ hτ).2)
          hc₂ hs hg'))
    filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1) (Metric.ball_mem_nhds s hδ)] with t ht
    have hin : ∀ τ ∈ uIcc s t,
        g.IsFraming (D₁ τ) U0₁ T0₁ Q0₁ ∧ g'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂ := fun τ hτ =>
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq]
        exact lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc hτ)
          (by simpa [Real.dist_eq, abs_sub_comm] using ht.2),
        ordConnected_Icc.uIcc_subset hs ht.1 hτ⟩
    intro u u' v v' _ _ _ _ h₁ h₂ h₃ h₄ a₁ a₂ a₃ a₄
    obtain ⟨η, hη, H⟩ := exists_value_eq_of_blocks hR₁ hc₁ hR₂ hc₂ hR hP hQ0 hQ0₁ hQ0₂ ho₁ ho₂
      hs hg h₁ hg' h₂ hℓg a₁ hℓg' a₂ hBg hBg'
    refine exists_value_trans ht.1 hBg hBg'
      (exists_value_trans hs hBg hBg' ⟨η, hη, H.mono fun k ⟨z, z₁, z₂⟩ => ⟨z, z₂, z₁⟩⟩
        (exists_value_eq_segment hR₁ hc₁ hR₂ hc₂ hR hP hQ0 hQ0₁ hQ0₂ ho₁ ho₂ hs ht.1
          (fun τ hτ => (hin τ hτ).1) (fun τ hτ => (hin τ hτ).2) hℓg hℓg' hBg hBg'))
      (exists_value_eq_of_blocks hR₁ hc₁ hR₂ hc₂ hR hP hQ0 hQ0₁ hQ0₂ ho₁ ho₂ ht.1
        (hin t right_mem_uIcc).1 h₃ (hin t right_mem_uIcc).2 h₄ hℓg a₃ hℓg' a₄ hBg hBg')
  exact isPreconnected_Icc.induction₂ Rel hloc htrans (fun s t _ _ => hsymm s t)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) f f' b b' ℓf ℓf' ℓb ℓb' hf hf' hb hb'
    hℓf hℓf' hℓb hℓb'

end Path

end FloerTheory.RectangleSigns

end
