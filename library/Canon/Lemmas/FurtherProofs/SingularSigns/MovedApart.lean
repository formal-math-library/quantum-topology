/-
Signs of borders which are moved apart.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.InverseFunction
import Canon.Lemmas.FurtherProofs.SingularSigns.Extension
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedApart.Basic

/-!
# Signs of borders which are moved apart

Operators on a manifold with a long neck are glued from operators on two pieces.  A border on the
first piece and one on the second one, both moved to their places in the manifold, give a border of
the glued operators.  In the end its sign is the product of the two signs.

## Main definition

* `FloerAnalysis.Orientation.Realisation.IsPlaced`: the border is moved to the first pieces.

## Main result

* `FloerAnalysis.Orientation.Realisation.HasSign.eventually_append`
-/

open Set Filter Topology SingularInstanton
open FurtherProofs.InstantonKnot FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Positive factors of two groups of further unknowns and equations. -/
private theorem exists_scaled_append {p₁ p₂ q₁ q₂ : ℕ}
    {T : E × (Fin (p₁ + p₂) → ℝ) →L[ℝ] F × (Fin (q₁ + q₂) → ℝ)} (hT : T.IsInvertible) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    ∃ S : E × (Fin (p₁ + p₂) → ℝ) →L[ℝ] F × (Fin (q₁ + q₂) → ℝ), S.IsInvertible ∧ sign T S = 1 ∧
      ∀ x a b y₁ y₂, (T (x, append p₁ p₂ (r₁ • a, r₂ • b))).2 = append q₁ q₂ (y₁, y₂) →
        S (x, append p₁ p₂ (a, b)) = ((T (x, append p₁ p₂ (r₁ • a, r₂ • b))).1,
          append q₁ q₂ (r₁⁻¹ • y₁, r₂⁻¹ • y₂)) := by
  have key {m n : ℕ} (a b : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
      Fin.append (fun _ => a) (fun _ => b) * append m n (x, y) = append m n (a • x, b • y) := by
    ext j
    refine j.addCases (fun j => ?_) fun j => ?_ <;> simp [append_apply]
  obtain ⟨S, hS, hs, h3⟩ := exists_scaled hT
    (a := Fin.append (fun _ => r₁) fun _ => r₂) (fun j => j.addCases
      (fun j => by simpa using h₁) fun j => by simpa using h₂)
    (b := Fin.append (fun _ => r₁⁻¹) fun _ => r₂⁻¹) (fun j => j.addCases
      (fun j => by simpa using h₁) fun j => by simpa using h₂)
  refine ⟨S, hS, hs, fun x a b y₁ y₂ h => ?_⟩
  rw [h3, key, h, key]

end FurtherProofs.InstantonKnot

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)
  {U1 : Submodule ℝ U} {T1 : Submodule ℝ T} {Q1 : Set (U → ℝ)} {U2 : Submodule ℝ U}
  {T2 : Submodule ℝ T} {Q2 : Set (U → ℝ)} {W₁ E₁ W₂ E₂ ι : Type*}
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- **Borders on the first pieces.**  In the end the vectors of the border `b`, moved by `τ i`, are
given on the first piece, up to an error which tends to zero, and its functions, moved by `τ' i`,
only see the first piece, both up to a positive factor. -/
structure IsPlaced (R₁ : Realisation U1 T1 Q1 W₁ E₁) (l : Filter ι)
    (P : ι → Pieces W E (W₁ × W₂) (E₁ × E₂)) (τ : ι → T → T) (τ' : ι → U → U) (r : ι → ℝ)
    (b : Border U T) : Prop where
  pos (i : ι) : 0 < r i
  vector (j : Fin b.m) : ∃ e : ι → E, Tendsto e l (𝓝 0) ∧
    ∀ᶠ i in l, ∃ (h : τ i (b.ψ j) ∈ T0) (h' : b.ψ j ∈ T1),
      R.tgt ⟨τ i (b.ψ j), h⟩ = r i • ((P i).glueF (R₁.tgt ⟨b.ψ j, h'⟩, 0) + e i)
  form (k : Fin b.n) : ∀ᶠ i in l, ∀ u : U0, ∀ v : U1, R₁.emb v = ((P i).cut (R.emb u)).1 →
    r i * b.Q (τ' i u) k = b.Q v k

variable {R} {R₁ : Realisation U1 T1 Q1 W₁ E₁} {R₂ : Realisation U2 T2 Q2 W₂ E₂}

section Placed

variable {l : Filter ι} {P : ι → Pieces W E (W₁ × W₂) (E₁ × E₂)} {τ : ι → T → T} {τ' : ι → U → U}
  {r : ι → ℝ} {b : Border U T}

/-- Borders whose vectors are in the end given on the first pieces. -/
theorem IsPlaced.of_eventually_eq (h0 : ∀ i, 0 < r i)
    (h1 : ∀ j : Fin b.m, ∀ᶠ i in l, ∃ (h : τ i (b.ψ j) ∈ T0) (h' : b.ψ j ∈ T1),
      R.tgt ⟨τ i (b.ψ j), h⟩ = r i • (P i).glueF (R₁.tgt ⟨b.ψ j, h'⟩, 0))
    (h2 : ∀ k : Fin b.n, ∀ᶠ i in l, ∀ u : U0, ∀ v : U1, R₁.emb v = ((P i).cut (R.emb u)).1 →
      r i * b.Q (τ' i u) k = b.Q v k) : R.IsPlaced R₁ l P τ τ' r b where
  pos := h0
  vector j := ⟨0, tendsto_const_nhds, (h1 j).mono fun i ⟨h, h', e⟩ => ⟨h, h', by simpa using e⟩⟩
  form := h2

variable {L₁ : W₁ →L[ℝ] E₁} {S : W₁ × (Fin b.m → ℝ) →L[ℝ] E₁ × (Fin b.n → ℝ)}

/-- The corner of an extension. -/
private theorem IsExtension.corner_eq (h : R₁.IsExtension L₁ b S) : corner S = L₁ :=
  ContinuousLinearMap.ext fun x => by simp [h.fst_eq]

/-- The vectors of the moved border. -/
private theorem IsPlaced.exists_vectors (hb : R.IsPlaced R₁ l P τ τ' r b)
    (h : R₁.IsExtension L₁ b S) : ∃ v : ι → Fin b.m → E,
      (∀ j, Tendsto (fun i => v i j - (P i).glueF ((S (0, Pi.single j 1)).1, 0)) l (𝓝 0)) ∧
      ∀ᶠ i in l, ∀ j, ∃ h : τ i (b.ψ j) ∈ T0, R.tgt ⟨τ i (b.ψ j), h⟩ = r i • v i j := by
  choose e he h1 using hb.vector
  refine ⟨fun i j => (P i).glueF ((S (0, Pi.single j 1)).1, 0) + e j i,
    fun j => by simpa using he j, (eventually_all.2 h1).mono fun i hi j => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hi j
  have h5 : (S (0, Pi.single j 1)).1 = R₁.tgt ⟨b.ψ j, h3⟩ := by
    rw [h.fst_eq, map_zero, zero_add]
    simp [Pi.single_apply]
  exact ⟨h2, by simp only [h4, h5]⟩

/-- The functions of the moved border. -/
private theorem IsExtension.snd_eq_smul (h : R₁.IsExtension L₁ b S)
    (hR₁ : Function.Surjective R₁.emb) {i : ι} (hf : ∀ k, ∀ u : U0, ∀ v : U1,
      R₁.emb v = ((P i).cut (R.emb u)).1 → r i * b.Q (τ' i u) k = b.Q v k) (u : U0)
    (p : Fin b.m → ℝ) :
    (S (((P i).cut (R.emb u)).1, r i • p)).2 = r i • (b.Q (τ' i u) + b.M.mulVec p) := by
  obtain ⟨v, hv⟩ := hR₁ ((P i).cut (R.emb u)).1
  rw [← hv, h.snd_eq, smul_add, Matrix.mulVec_smul]
  exact congrArg (· + _) (funext fun k => (hf k u v hv).symm)

end Placed

/-- **The sign of two borders which are moved apart**: the product of their signs. -/
theorem HasSign.eventually_append [CompleteSpace W] [CompleteSpace E] [CompleteSpace W₁]
    [CompleteSpace W₂] {l : Filter ι}
    {P : ι → Pieces W E (W₁ × W₂) (E₁ × E₂)} (hP : IsExhausting l P) {τ₁ τ₂ : ι → T → T}
    {τ₁' τ₂' : ι → U → U} {r₁ r₂ : ι → ℝ} {b c : Border U T}
    (hb : R.IsPlaced R₁ l P τ₁ τ₁' r₁ b)
    (hc : R.IsPlaced R₂ l (fun i => (P i).swap) τ₂ τ₂' r₂ c) (hR₁ : Function.Surjective R₁.emb)
    (hR₂ : Function.Surjective R₂.emb) {L : ι → W →L[ℝ] E} {L₁ : W₁ →L[ℝ] E₁} {L₂ : W₂ →L[ℝ] E₂}
    (hL : IsSplitting l P L (L₁.prodMap L₂)) {σ : BorderFunction W E} {σ₁ : BorderFunction W₁ E₁}
    {σ₂ : BorderFunction W₂ E₂} {𝒟 : Set (W →L[ℝ] E)} {𝒟₁ : Set (W₁ →L[ℝ] E₁)}
    {𝒟₂ : Set (W₂ →L[ℝ] E₂)} {χ s₁ s₂ : ℤ} (hσ : Orients 𝒟 σ)
    (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hL' : ∀ᶠ i in l, L i ∈ 𝒟) (hL₁ : L₁ ∈ 𝒟₁)
    (hL₂ : L₂ ∈ 𝒟₂) (h₁ : R₁.HasSign L₁ σ₁ b s₁) (h₂ : R₂.HasSign L₂ σ₂ c s₂) :
    ∀ᶠ i in l, R.HasSign (L i) σ
      ((b.transport (τ₁ i) (τ₁' i)).append (c.transport (τ₂ i) (τ₂' i)))
      ((-1) ^ (b.m * (c.m + c.n)) * (χ * (s₁ * s₂))) := by
  obtain ⟨S₁, hS₁, i₁, rfl⟩ := h₁
  obtain ⟨S₂, hS₂, i₂, rfl⟩ := h₂
  have e₁ := hS₁.corner_eq
  have e₂ := hS₂.corner_eq
  obtain ⟨v₁, hv₁, hv₁'⟩ := hb.exists_vectors hS₁
  obtain ⟨v₂, hv₂, hv₂'⟩ := hc.exists_vectors hS₂
  obtain ⟨T', hT', -, hTi⟩ := hP.exists_vectors (S := together S₁ S₂)
    (by rwa [corner_together, e₁, e₂]) (isInvertible_together i₁ i₂)
    (v := fun i => Fin.append (v₁ i) (v₂ i)) fun j => j.addCases
      (fun j => (hv₁ j).congr fun i => by
        rw [single_castAdd, together_apply, show S₂ ((0 : W₁ × W₂).2, 0) = 0 from map_zero S₂]
        simp) fun j => (hv₂ j).congr fun i => by
        rw [single_natAdd, together_apply, show S₁ ((0 : W₁ × W₂).1, 0) = 0 from map_zero S₁]
        simp [Pieces.swap]
  obtain ⟨ε, hε, h3⟩ := hχ S₁ S₂ (e₁ ▸ hL₁) (e₂ ▸ hL₂) i₁ i₂
  rw [e₁, e₂] at h3
  filter_upwards [h3, hTi, hL ε hε, hL', hv₁', eventually_all.2 hb.form, hv₂',
    eventually_all.2 hc.form] with i h3 h4 h5 h6 v₁' f₁ v₂' f₂
  obtain ⟨S, hS, hs, hS'⟩ := exists_scaled_append h4.1 (hb.pos i) (hc.pos i)
  have hsnd (x : W) (a : Fin b.m → ℝ) (a' : Fin c.m → ℝ) :
      (T' i (x, append b.m c.m (r₁ i • a, r₂ i • a'))).2 = append b.n c.n
        ((S₁ (((P i).cut x).1, r₁ i • a)).2, (S₂ (((P i).cut x).2, r₂ i • a')).2) := by
    rw [hT', together_apply]
  have hext : R.IsExtension (L i) ((b.transport (τ₁ i) (τ₁' i)).append
      (c.transport (τ₂ i) (τ₂' i))) S := by
    have hmem (j : Fin (b.m + c.m)) :
        Fin.append (fun j => τ₁ i (b.ψ j)) (fun j => τ₂ i (c.ψ j)) j ∈ T0 := by
      refine j.addCases (fun j => ?_) fun j => ?_
      · rw [Fin.append_left]
        exact (v₁' j).1
      · rw [Fin.append_right]
        exact (v₂' j).1
    refine ⟨hmem, fun x p => ?_, fun u p => ?_⟩
    · obtain ⟨⟨p₁, p₂⟩, rfl⟩ := (append b.m c.m).surjective p
      refine (congrArg Prod.fst (hS' x p₁ p₂ _ _ (hsnd x p₁ p₂))).trans ?_
      rw [hT']
      refine congrArg (L i x + ·) ((Fin.sum_univ_add _).trans
        (Eq.trans ?_ (Fin.sum_univ_add (fun j : Fin (b.m + c.m) =>
          append b.m c.m (p₁, p₂) j • R.tgt ⟨_, hmem j⟩)).symm))
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
      · obtain ⟨_, h7⟩ := v₁' j
        simp [append_apply, h7, smul_smul, mul_comm]
      · obtain ⟨_, h7⟩ := v₂' j
        simp [append_apply, h7, smul_smul, mul_comm]
    · obtain ⟨⟨p₁, p₂⟩, rfl⟩ := (append b.m c.m).surjective p
      refine (congrArg Prod.snd (hS' _ p₁ p₂ _ _ (hsnd _ p₁ p₂))).trans ?_
      have h7 : (S₂ (((P i).cut (R.emb u)).2, r₂ i • p₂)).2 = _ :=
        hS₂.snd_eq_smul (P := fun i => (P i).swap) hR₂ f₂ u p₂
      rw [hS₁.snd_eq_smul hR₁ f₁, h7, inv_smul_smul₀ (hb.pos i).ne', inv_smul_smul₀ (hc.pos i).ne']
      change append b.n c.n (b.Q (τ₁' i u) + b.M.mulVec p₁, c.Q (τ₂' i u) + c.M.mulVec p₂) =
        Fin.append (b.Q (τ₁' i u)) (c.Q (τ₂' i u)) + (Matrix.of fun i j => Fin.addCases
          (fun k => Fin.addCases (b.M k) 0 j) (fun k => Fin.addCases 0 (c.M k) j) i).mulVec
            (append b.m c.m (p₁, p₂))
      ext k
      refine k.addCases (fun k => ?_) fun k => ?_ <;>
        simp [append_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  have h8 : corner ((P i).glued (L i) (together S₁ S₂)) ∈ 𝒟 := by rwa [Pieces.corner_glued]
  have h9 : corner (T' i) ∈ 𝒟 := by
    have h10 : corner (T' i) = L i := ContinuousLinearMap.ext fun x => by simp [hT']
    rwa [h10]
  refine ⟨S, hext, hS, (hσ.eq_mul_sign h9 (hext.corner_eq.symm ▸ h6) h4.1 hS).trans ?_⟩
  rw [hs, mul_one, hσ.eq_mul_sign h8 h9 h4.2.1 h4.1, h4.2.2, mul_one]
  exact h3 _ h6 h5

end FloerAnalysis.Orientation.Realisation
