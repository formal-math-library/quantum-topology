/-
Borders which stay in place, beside borders which move away.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadPieces

/-!
# Borders beside one which moves away

Operators on a manifold with a long end are glued from an operator on the manifold and one on a
cylinder.  A border of the first one which stays in place and one of the second one which moves away
give a border of the glued operators.  In the end its sign is the product of their signs.

## Main definition

* `FloerAnalysis.Orientation.Realisation.HasPlacedSign`: signs of borders on the first pieces.

## Main results

* `FloerAnalysis.Orientation.Realisation.HasReadSign.eventually_append`
* `FloerAnalysis.Orientation.Realisation.eventually_transportSign_iff`: transport along a line.
* `FloerAnalysis.Orientation.Realisation.hasReadSign_empty`: the empty border.
-/

open Set Filter Topology SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

open FurtherProofs.InstantonKnot (BorderFunction IsExhausting IsOperatorClass IsSplitting
  Multiplies Orients Pieces corner)

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E W₁ E₁ W₂ E₂ ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- The borders `(ψ i, Q i, M)` are on the first pieces borders of the operator `L` with the sign
`s`. -/
def HasPlacedSign (R : Realisation U0 T0 Q0 W E) (N : Seminorm ℝ U0) (N' : Seminorm ℝ T0)
    (l : Filter ι) (P : ι → Pieces W E (W₁ × W₂) (E₁ × E₂)) (L : W₁ →L[ℝ] E₁)
    (σ : BorderFunction W₁ E₁) {m n : ℕ} (ψ : ι → Fin m → T) (Q : ι → U → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (s : ℤ) : Prop :=
  ∃ (S : W₁ × (Fin m → ℝ) →L[ℝ] E₁ × (Fin n → ℝ)) (r : ι → ℝ), corner S = L ∧ S.IsInvertible ∧
    σ S = s ∧ R.IsPlacedBy N N' l P S r ψ Q M

variable {R : Realisation U0 T0 Q0 W E}

/-- The sign of the empty border. -/
theorem hasReadSign_empty {S : W × (Fin 0 → ℝ) →L[ℝ] E × (Fin 0 → ℝ)} (hS : S.IsInvertible)
    (σ : BorderFunction W E) : R.HasReadSign (corner S) σ
      (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border U T) (σ S) := by
  refine ⟨S, ⟨⟨fun j => j.elim0, fun x p => ?_⟩, hS, .id ℝ _, by simp [ContinuousLinearMap.det],
    fun _ _ _ _ => Subsingleton.elim _ _⟩, rfl⟩
  rw [Subsingleton.elim p 0, FurtherProofs.InstantonKnot.corner_apply]
  exact (add_eq_left.2 (Fintype.sum_empty (ι := Fin 0) _)).symm

variable {N : Seminorm ℝ U0} {N' : Seminorm ℝ T0} {D' : U → T} {L : W →L[ℝ] E} {b : Border U T}

/-- **Borders which stay in place** while the second piece moves away. -/
private theorem Reads.isPlacedBy {l : Filter ι} {P : ι → Pieces W E (W × W₂) (E × E₂)}
    {S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)} (h : R.Reads L b S) (hD : R.Realises D' L)
    (hPF : ∀ f, Tendsto (fun i => (P i).glueF (f, 0)) l (𝓝 f))
    (hP : ∀ x, Tendsto (fun i => (P i).glue (x, 0)) l (𝓝 x))
    (hQ : ∀ k, (IsLinearMap ℝ fun u : U0 => b.Q u k) ∧ ∀ d > 0, ∃ C, ∀ᶠ i in l, ∀ u : U0,
      |b.Q u k| ≤ d * N u + C * ‖((P i).cut (R.emb u)).1‖) :
    R.IsPlacedBy N N' l P S 1 (fun _ => b.ψ) (fun _ => b.Q) b.M where
  pos _ := one_pos
  mem _ := h.mem
  tendsto_vector j := by
    have h1 : (S (0, Pi.single j 1)).1 = R.tgt ⟨b.ψ j, h.mem j⟩ := by
      rw [h.fst_eq]
      simp [Pi.single_apply]
    rw [h1]
    simpa using (hPF (R.tgt ⟨b.ψ j, h.mem j⟩)).const_sub (R.tgt ⟨b.ψ j, h.mem j⟩)
  exists_vector_le j := ⟨N' ⟨b.ψ j, h.mem j⟩, by simp⟩
  isLinearMap _ := ⟨fun u v => funext fun k => (hQ k).1.map_add u v,
    fun c u => funext fun k => (hQ k).1.map_smul c u⟩
  exists_form_le k δ hδ := by
    simpa using (hQ k).2 δ hδ
  exists_lastMap := by
    obtain ⟨A, hA, hAQ⟩ := h.exists_lastMap
    refine ⟨A, hA, fun y => ?_⟩
    have h1 := h.isInvertible.self_apply_inverse (0, y)
    obtain ⟨u, hu, -⟩ := h.exists_good hD (x := (S.inverse (0, y)).1) (p := (S.inverse (0, y)).2)
      (f := 0) ((congrArg Prod.fst h1).trans (map_zero _).symm)
    refine ⟨fun _ => u, ⟨N u, by simp⟩, ?_, ?_⟩
    · simpa [hu] using (hP (S.inverse (0, y)).1).const_sub (S.inverse (0, y)).1
    · simpa using tendsto_const_nhds.congr fun _ => (hAQ u (S.inverse (0, y)).2 y (hu ▸ h1)).symm

/-- What holds at all late times `2 r + b` holds at all late times. -/
private theorem eventually_of_Ioi {p : ℝ → Prop} {b : ℝ}
    (h : ∀ᶠ r : Ioi (0 : ℝ) in atTop, p (2 * r + b)) : ∀ᶠ a in atTop, p a := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2 * r + b)] with a ha
  have h1 : (r : ℝ) ≤ (a - b) / 2 := by linarith
  have h2 := hr ⟨(a - b) / 2, lt_of_lt_of_le r.2 h1⟩ h1
  rwa [mul_div_cancel₀ _ two_ne_zero, sub_add_cancel] at h2

/-- **Borders beside one which moves away.**  For late times `2 r + c` the operators `A` are glued
from `L` and `K`.  The border `b` of `L` stays in place, and the border of `K` moves away. -/
theorem HasReadSign.eventually_append [CompleteSpace W] [CompleteSpace E] [CompleteSpace W₂]
    {σ σ₁ : BorderFunction W E} {s : ℤ} (hb : R.HasReadSign L σ₁ b s) (hD' : R.Realises D' L)
    {P : Ioi (0 : ℝ) → Pieces W E (W × W₂) (E × E₂)} (hP : IsExhausting atTop P)
    (hF : ∀ f, Tendsto (fun r => (P r).glueF (f, 0)) atTop (𝓝 f))
    (hG : ∀ x, Tendsto (fun r => (P r).glue (x, 0)) atTop (𝓝 x))
    (hQ : ∀ k, (IsLinearMap ℝ fun u : U0 => b.Q u k) ∧ ∀ d > 0, ∃ C, ∀ᶠ r in atTop, ∀ u : U0,
      |b.Q u k| ≤ d * N u + C * ‖((P r).cut (R.emb u)).1‖)
    {A : ℝ → W →L[ℝ] E} {D : ℝ → U → T} (hD : ∀ a, R.Realises (D a) (A a))
    (hN : ∃ C, ∀ a (u : U0) (f : T0), D a u = f → N u ≤ C * (‖R.emb u‖ + N' f))
    {𝒟 𝒟₁ : Set (W →L[ℝ] E)} {𝒟₂ : Set (W₂ →L[ℝ] E₂)} {σ₂ : BorderFunction W₂ E₂}
    (hσ : Orients 𝒟 σ) (h : Multiplies atTop P 1 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hA' : ∀ a, A a ∈ 𝒟)
    {K : W₂ →L[ℝ] E₂} (hL : L ∈ 𝒟₁) (hK : K ∈ 𝒟₂) {c : ℝ}
    (hA : IsSplitting atTop P (fun r => A (2 * r + c)) (L.prodMap K)) {m n : ℕ}
    {ψ : ℝ → Fin m → T} {q : ℝ → U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {s' : ℤ}
    (hb' : R.HasPlacedSign N N' atTop (fun r => (P r).swap) K σ₂ (fun r => ψ (2 * r + c))
      (fun r => q (2 * r + c)) M s') :
    ∀ᶠ a in atTop, R.HasReadSign (A a) σ (b.append ⟨m, n, ψ a, q a, M⟩)
      ((-1) ^ (b.m * (m + n)) * (s * s')) := by
  obtain ⟨S, hS, rfl⟩ := hb
  obtain ⟨S', r, rfl, hS', rfl, hb'⟩ := hb'
  have h1 := IsPlacedBy.eventually_hasReadSign_append hP (S₁ := S) (hS.corner_eq ▸ hA)
    (.of_forall fun r => hD _) (hN.imp fun C hC => .of_forall fun r => hC _) hσ h
    (.of_forall fun r => hA' _) hS.isInvertible hS' (hS.corner_eq ▸ hL) hK hb'
    (hS.isPlacedBy hD' hF hG hQ)
  simp only [one_mul] at h1
  exact eventually_of_Ioi h1

/-- Functions which are nearly bounded far from an end are controlled. -/
private theorem areControlled {P : Ioi (0 : ℝ) → Pieces W E (W × W₂) (E × E₂)}
    (hP : IsExhausting atTop P) {Q : Set (U → ℝ)} (hQ : ∀ q ∈ Q, (IsLinearMap ℝ fun u : U0 => q u) ∧
      ∀ d > 0, ∃ C, ∀ᶠ r in atTop, ∀ u : U0, |q u| ≤ d * N u + C * ‖((P r).cut (R.emb u)).1‖) :
    R.AreControlled N Q := fun q hq => ⟨(hQ q hq).1, fun d hd => by
  obtain ⟨B, hB⟩ := (hQ q hq).2 d hd
  obtain ⟨c, -, -, hc⟩ := hP.exists_one_le 0
  obtain ⟨r, h3, h4⟩ := (hB.and hc).exists
  refine ⟨|B| * c, fun u => (h3 u).trans (add_le_add_right ?_ _)⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self B) ((norm_fst_le _).trans (h4.norm_cut _)) (norm_nonneg _)
    (abs_nonneg B)⟩

/-- **Transport along a line of operators** compares borders at its two ends. -/
theorem eventually_transportSign_iff [CompleteSpace W] [CompleteSpace E] {σ : BorderFunction W E}
    {P : Ioi (0 : ℝ) → Pieces W E (W × W₂) (E × E₂)} (hP : IsExhausting atTop P) {Q : Set (U → ℝ)}
    (hQ : ∀ q ∈ Q, (IsLinearMap ℝ fun u : U0 => q u) ∧ ∀ d > 0, ∃ C, ∀ᶠ r in atTop, ∀ u : U0,
      |q u| ≤ d * N u + C * ‖((P r).cut (R.emb u)).1‖) (hs : ∀ u : U0, (∀ q ∈ Q, q u = 0) → u = 0)
    {A : ℝ → W →L[ℝ] E} {D : ℝ → U → T} (hD : ∀ a, R.Realises (D a) (A a)) (hA : Continuous A)
    (hN : ∃ C, ∀ a (u : U0) (f : T0), D a u = f → N u ≤ C * (‖R.emb u‖ + N' f))
    {𝒟 : Set (W →L[ℝ] E)} (h𝒟 : ∀ {L L'}, L ∈ 𝒟 → L' ∈ 𝒟 →
      L' - L ∈ FurtherProofs.PropertyP.approximable _ _) (hσ : Orients 𝒟 σ) (hA' : ∀ a, A a ∈ 𝒟)
    {f g : ℝ → Border U T} {s s' : ℤ} (hf : ∀ᶠ a in atTop, R.HasReadSign (A a) σ (f a) s)
    (hg : ∀ᶠ a in atTop, R.HasReadSign (A (-a)) σ (g a) s')
    (hfQ : ∀ a i, (fun u => (f a).Q u i) ∈ Q) (hgQ : ∀ a i, (fun u => (g a).Q u i) ∈ Q) (t : ℤ) :
    (∀ᶠ a in atTop, TransportSign (fun r => D (a * (1 - 2 * r))) U0 T0 Q (f a) (g a) t) ↔
      t = s * s' := by
  have hclass : IsOperatorClass 𝒟 := ⟨h𝒟, by
    obtain ⟨a, S, h3, -⟩ := hf.exists
    exact ⟨_, _, S, h3.corner_eq ▸ hA' a, h3.isInvertible⟩⟩
  refine (eventually_congr (q := fun _ => t = s * s') ?_).trans eventually_const
  filter_upwards [hf, hg] with a h3 h4
  exact transportSign_iff_of_hasReadSign (L := fun r => A (a * (1 - 2 * r))) (fun r _ => hD _)
    (hA.comp (by fun_prop)).continuousOn (areControlled hP hQ) hs
    (hN.imp fun C hC => .of_forall fun r => hC _) hclass hσ (fun r _ => hA' _)
    (by simpa using h3) (by convert h4 using 2; ring) (hfQ a) (hgQ a)

end FloerAnalysis.Orientation.Realisation
