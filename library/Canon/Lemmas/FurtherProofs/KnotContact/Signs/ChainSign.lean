/-
The signs of problems that hang at each other in a chain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChainNear
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GluedSign

/-!
# The signs of chained problems

A problem that is near the problems of a chain is framed by equations near theirs, and its sign is
the product of their signs, up to the order of the equations.

## Main results

* `KnotContact.DiscProblem.Chain.exists_hasSign`
-/

open List Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Some of the equations may be changed by little, and the images of the added unknowns may be
multiplied by positive numbers. -/
theorem EndOperator.IsCap.exists_hasSign_of_near_left {top : EndOperator} {r : Vec}
    (h : top.IsCap r) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ (η A' M' : ℝ),
      0 < η ∧ ∀ {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {u n k : ℕ}
        {ψ ψ' : Fin u → ℂ → Vec} {q q' : Fin n → (ℂ → Vec) → ℝ} {Q : Fin k → (ℂ → Vec) → ℝ}
        {σ : ℤˣ}, EndProblem.IsComparable ⟨F, B, u, ψ, n + k, Fin.append q Q⟩ top r →
        (∀ j, ψ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        EndProblem.IsPiece ⟨F, B, u, ψ, n + k, Fin.append q Q⟩ N A M δ →
        EndProblem.HasSign ⟨F, B, u, ψ, n + k, Fin.append q Q⟩ top r σ →
        (∀ j, ∃ c > (0 : ℝ), ψ' j = c • ψ j) →
        (∀ i, ∃ f f' : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z, ‖f' z - f z‖ ≤ η * ‖f z‖) ∧
          (∀ ξ, q i ξ = f.sum fun z ℓ => ℓ (ξ z)) ∧ ∀ ξ, q' i ξ = f'.sum fun z ℓ => ℓ (ξ z)) →
        let Z : EndProblem := ⟨F, B, u, ψ', n + k, Fin.append q' Q⟩
        Z.IsPiece N A' M' δ ∧ Z.IsComparable top r ∧ Z.HasSign top r σ := by
  obtain ⟨δ₀, hδ₀, hnear⟩ := h.exists_hasSign_of_near_perm
  refine ⟨δ₀, hδ₀, fun δ hδ N A M => ?_⟩
  obtain ⟨η, A', M', hη, hnear⟩ := hnear δ hδ N A M
  refine ⟨η, A', M', hη, fun {F B u n k ψ ψ' q q' Q σ} hZ hψ hp hs hc hq => ?_⟩
  intro Z
  obtain ⟨-, -, X, f, -, -, -, -, -, -, -, -, hf, -⟩ := id hp
  have h1 (i : Fin (n + k)) : ∃ f f' : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z, ‖f' z - f z‖ ≤ η * ‖f z‖) ∧
      (∀ ξ, Fin.append q Q i ξ = f.sum fun z ℓ => ℓ (ξ z)) ∧
        ∀ ξ, Fin.append q' Q i ξ = f'.sum fun z ℓ => ℓ (ξ z) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hq i
    · refine ⟨_, f (Fin.natAdd n i), fun z => (norm_eq_zero.2 (sub_self _)).trans_le
        (by positivity), hf _, fun ξ => ?_⟩
      rw [Fin.append_right, ← hf]
      exact (congrFun (Fin.append_right q Q i) ξ).symm
  simpa using hnear _ Z σ hZ hψ hp hs rfl rfl rfl rfl 1 1 hc h1

namespace DiscProblem

variable {m : ℕ} {P : Fin (m + 1) → DiscProblem}

/-- The punctures that remain are in the order of the problems. -/
theorem Chain.flatten_ofFn_source (G : Chain P) {α : Type*}
    (g : (Σ i, Fin (P i).arity) → List α) : (ofFn fun l => g (G.source l)).flatten =
      (ofFn fun i => (ofFn fun l : Fin (P i).arity =>
        if i = Fin.last m ∨ (l : ℕ) + 1 < (P i).arity then g ⟨i, l⟩ else []).flatten).flatten := by
  let r (x x' : Σ i, Fin (P i).arity) : Prop := x.1 < x'.1 ∨ x.1 = x'.1 ∧ (x.2 : ℕ) < x'.2
  let L (i : Fin (m + 1)) : List (Σ i, Fin (P i).arity) := (ofFn fun l : Fin (P i).arity =>
    if i = Fin.last m ∨ (l : ℕ) + 1 < (P i).arity then [⟨i, l⟩] else []).flatten
  have hL i x : x ∈ L i ↔ x.1 = i ∧ (x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < (P x.1).arity) := by
    simp only [L, mem_flatten, mem_ofFn, exists_exists_eq_and]
    constructor
    · rintro ⟨l, hl⟩
      split_ifs at hl with h
      · obtain rfl := mem_singleton.1 hl
        exact ⟨rfl, h⟩
      · simp at hl
    · rintro ⟨rfl, h⟩
      exact ⟨x.2, by simp [h]⟩
  have h : ofFn G.source = (ofFn L).flatten := by
    have : Std.Asymm r := ⟨fun x x' h => by simp only [r] at h ⊢; lia⟩
    refine Pairwise.eq_of_mem_iff (r := r) (pairwise_ofFn.2 fun l l' h => G.lt_of_lt l l' h)
      (pairwise_flatten.2 ⟨forall_mem_ofFn_iff.2 fun i => pairwise_flatten.2
        ⟨forall_mem_ofFn_iff.2 fun l => ?_, pairwise_ofFn.2 fun l l' h x hx x' hx' => ?_⟩,
          pairwise_ofFn.2 fun i i' h x hx x' hx' => .inl ?_⟩) fun x => ?_
    · split_ifs <;> simp
    · split_ifs at hx hx' <;> simp_all [r]
    · rwa [((hL i x).1 hx).1, ((hL i' x').1 hx').1]
    · rw [mem_ofFn, ← Set.mem_range, G.range_source]
      simp only [mem_flatten, mem_ofFn, exists_exists_eq_and, hL, exists_eq_left', mem_ofPred_eq]
  have h1 := congrArg (fun l => (l.map g).flatten) h
  simp only [map_ofFn, map_flatten, flatten_flatten] at h1
  refine h1.trans (congrArg (fun f => (ofFn f).flatten) (funext fun i => ?_))
  simp only [L, Function.comp_apply, map_flatten, map_ofFn, flatten_flatten]
  refine congrArg (fun f => (ofFn f).flatten) (funext fun l => ?_)
  simp only [Function.comp_apply]
  split_ifs <;> simp

/-- The number of equations at the punctures of the problems before `P i`. -/
theorem Chain.sum_index_eq (G : Chain P) (E : ∀ i, Fin (P i).arity → EndOperator)
    (i : Fin (m + 1)) : ∑ l with (G.source l).1 < i, (E (G.source l).1 (G.source l).2).index =
      ∑ j with j < i, chainIndex P E j := by
  have h := congrArg length (G.flatten_ofFn_source fun x =>
    if x.1 < i then replicate (E x.1 x.2).index () else [])
  simp only [length_flatten, map_ofFn, sum_ofFn, Function.comp_apply, apply_ite length,
    length_replicate, length_nil] at h
  rw [Finset.sum_filter, Finset.sum_filter, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj <;> simp [chainIndex]

/-- Points away from the punctures of the problems are no punctures of the chained problem. -/
private theorem Chain.exists_forall_ne (G : Chain P) (hpos : ∀ i : Fin m, 0 < (P i.castSucc).arity)
    (hinj : ∀ i, Function.Injective (P i).puncture) (L : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ η₀ > 0, ∀ η ∈ Ioc 0 η₀, ∀ {X : Fin (m + 1) → Finset ℂ} {t : ℝ} {y lam : Fin (m + 1) → ℝ}
      {ρ : Fin m → ℝ} {b : ∀ i, Fin (P i).arity → ℝ} {a : Fin G.arity → ℝ}
      {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
      {φ : ∀ i, Fin (P i).unknowns → ℂ → Vec}, G.IsChained X t η y lam ρ b a F B φ →
      ∀ i (z : ℂ), ‖z‖ ≤ L → (∀ l, d ≤ ‖z - (P i).puncture l‖) →
        ∀ l, (y i + lam i * z : ℂ) ≠ a l := by
  obtain ⟨s, hs, hs'⟩ : ∃ s > 0, ∀ i l l', l ≠ l' → s ≤ |(P i).puncture l - (P i).puncture l'| := by
    obtain ⟨s, hs⟩ := Finite.exists_ge
      fun x : Σ i, {x : Fin (P i).arity × Fin (P i).arity // x.1 ≠ x.2} =>
        (⟨|(P x.1).puncture x.2.1.1 - (P x.1).puncture x.2.1.2|,
          abs_pos.2 (sub_ne_zero.2 ((hinj _).ne x.2.2))⟩ : Ioi (0 : ℝ))
    exact ⟨s, s.2, fun i l l' h => hs ⟨i, (l, l'), h⟩⟩
  choose B₀ hB₀ using fun i => Finite.exists_le fun l => |(P i).puncture l|
  obtain ⟨B₁, hB₁⟩ := Finite.exists_le B₀
  obtain ⟨W, hW, hBW, hLW⟩ : ∃ W : ℝ, 1 ≤ W ∧ (∀ i l, |(P i).puncture l| + 1 ≤ W) ∧ L ≤ W :=
    ⟨|B₁| + |L| + 1, by linarith [abs_nonneg B₁, abs_nonneg L],
      fun i l => by linarith [hB₀ i l, hB₁ i, le_abs_self B₁, abs_nonneg L],
      by linarith [abs_nonneg B₁, le_abs_self L]⟩
  refine ⟨min (1 / 2) (min d s / (4 * W)), by positivity, fun η hη => ?_⟩
  intro X t y lam ρ b a F B φ h i z hz hzd l hl
  have hη0 := hη.1
  have hη1 : η ≤ 1 / 2 := hη.2.trans (min_le_left _ _)
  have hη2 : η * (4 * W) ≤ min d s :=
    (le_div_iff₀ (by positivity)).1 (hη.2.trans (min_le_right _ _))
  have hη3 := hη2.trans (min_le_left _ _)
  have hη4 := hη2.trans (min_le_right _ _)
  have hlam := h.pos
  have hstep (j : Fin m) : 2 * lam j.succ ≤ η * lam j.castSucc := by
    have h1 := mul_le_mul_of_nonneg_left (h.radius_le j) hη0.le
    have h2 := mul_le_mul_of_nonneg_right hη1 (mul_pos hη0 (hlam j.castSucc)).le
    linarith [h.lam_le j]
  have hu i l : |(b i l - y i) / lam i - (P i).puncture l| ≤ η := (h.isNearOn i).abs_sub_le l
  have hb i l : |b i l - y i| ≤ W * lam i := by
    have h1 := abs_sub_abs_le_abs_sub ((b i l - y i) / lam i) ((P i).puncture l)
    rw [abs_div, abs_of_pos (hlam i)] at h1
    exact (div_le_iff₀ (hlam i)).1 (by linarith [hu i l, hBW i l])
  choose l₀ hl₀ using fun i : Fin m => show ∃ l : Fin (P i.castSucc).arity,
    (l : ℕ) + 1 = (P i.castSucc).arity from ⟨⟨_, Nat.sub_one_lt (hpos i).ne'⟩,
      Nat.sub_add_cancel (hpos i)⟩
  have hnest := abs_sub_le_of_nested (y := y) hlam (B := W) (by positivity)
    (fun j => (hstep j).trans (mul_le_of_le_one_left (hlam _).le (by linarith))) fun j => by
      rw [← h.eq_centre j (l₀ j) (hl₀ j)]
      exact hb _ _
  have hx := h.eq_puncture l
  have hrem := G.range_source.le ⟨l, rfl⟩
  generalize G.source l = x at hx hrem
  obtain ⟨i', l'⟩ := x
  rw [← hx] at hl
  have hz' : (lam i : ℂ) * z = (b i' l' - y i : ℝ) := by
    rw [Complex.ofReal_sub, ← hl, add_sub_cancel_left]
  have hlz : |b i' l' - y i| ≤ W * lam i := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hz', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hlam i).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz.trans hLW) (hlam i).le
  have hz'' : z = ((b i' l' - y i) / lam i : ℝ) := by
    rw [Complex.ofReal_div, ← hz', mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hlam i).ne')]
  have hzd' l : d ≤ |(b i' l' - y i) / lam i - (P i).puncture l| := by
    have h1 := hzd l
    rwa [hz'', ← Complex.ofReal_sub, Complex.norm_real] at h1
  have hηW := mul_le_mul_of_nonneg_left hW hη0.le
  -- the places of the later problems are near the last puncture
  have hfar (k : Fin m) (j) (hj : k.castSucc < j) (w : ℝ) (hw : |w - y j| ≤ W * lam j) :
      |(w - y k.succ) / lam k.castSucc| ≤ W * η := by
    have h1 := (hnest j k.succ (Fin.castSucc_lt_iff_succ_le.1 hj)).2
    have h2 := mul_le_mul_of_nonneg_left (hstep k) (show 0 ≤ W by positivity)
    rw [abs_div, abs_of_pos (hlam _), div_le_iff₀ (hlam _)]
    linarith [abs_sub_le w (y j) (y k.succ), mul_pos (show 0 < W by positivity) (hlam j)]
  have hl₀' (k : Fin m) := hu k.castSucc (l₀ k)
  simp only [fun k => h.eq_centre k _ (hl₀ k)] at hl₀'
  rcases lt_trichotomy i' i with hi | rfl | hi
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_le (Fin.le_last i)).ne
    have h1 := hs' _ (l₀ k) l' fun h1 =>
      (hrem.resolve_left (hi.trans_le (Fin.le_last i)).ne).ne (h1 ▸ hl₀ k)
    have h2 := hfar k i hi _ hlz
    have h3 := hu k.castSucc l'
    have h4 : (b k.castSucc l' - y k.castSucc) / lam k.castSucc =
        (y k.succ - y k.castSucc) / lam k.castSucc +
          (b k.castSucc l' - y k.succ) / lam k.castSucc := by ring
    rw [h4] at h3
    have h5 := hl₀' k
    rw [abs_le] at h2 h3 h5
    exact (abs_lt.2 ⟨by linarith, by linarith⟩).not_ge h1
  · linarith [hzd' l', hu i' l']
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_le (Fin.le_last i')).ne
    have h1 := hfar k i' hi _ (hb i' l')
    have h2 := hzd' (l₀ k)
    have h3 := hl₀' k
    have h4 : (b i' l' - y k.castSucc) / lam k.castSucc =
        (y k.succ - y k.castSucc) / lam k.castSucc + (b i' l' - y k.succ) / lam k.castSucc := by
      ring
    rw [h4] at h2
    rw [abs_le] at h1 h3
    exact (abs_lt.2 ⟨by linarith, by linarith⟩).not_ge h2

/-- Chained problems are so with a larger bound. -/
theorem Chain.IsChained.mono {G : Chain P} {X : Fin (m + 1) → Finset ℂ} {t η η' : ℝ}
    {y lam : Fin (m + 1) → ℝ} {ρ : Fin m → ℝ} {b : ∀ i, Fin (P i).arity → ℝ} {a : Fin G.arity → ℝ}
    {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {φ : ∀ i, Fin (P i).unknowns → ℂ → Vec} (h : G.IsChained X t η y lam ρ b a F B φ) (hη0 : 0 < η)
    (hη : η ≤ η') : G.IsChained X t η' y lam ρ b a F B φ := by
  have hρ i : 0 < ρ i := pos_of_mul_pos_right ((h.pos _).trans_le (h.lam_le i)) hη0.le
  exact ⟨h.strictMono, h.pos, h.zero,
    fun i => (h.lam_le i).trans (mul_le_mul_of_nonneg_right hη (hρ i).le),
    fun i => (h.radius_le i).trans (mul_le_mul_of_nonneg_right hη (h.pos _).le), h.eq_puncture,
    h.eq_centre, fun i => (h.isNearOn i).mono hη, fun i l =>
      let ⟨b, hb, h⟩ := h.image i l
      ⟨b, hb, fun z => ⟨(h z).1.trans hη, (h z).2⟩⟩⟩

/-- The lists of a chain of problems at their places. -/
private theorem ofLists_chain {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {y lam : Fin (m + 1) → ℝ} (h : y 0 = 0 ∧ lam 0 = 1) (hlam : ∀ i, 0 < lam i)
    {u n : Fin (m + 1) → ℕ} (c : ∀ i, Fin (u i) → ℝ) (φ : ∀ i, Fin (u i) → ℂ → Vec)
    (q : ∀ i, Fin (n i) → (ℂ → Vec) → ℝ) (l : List ((ℂ → Vec) → ℝ)) :
    EndProblem.ofLists F B
      ((ofFn fun i => (ofFn fun j z => c i j • φ i j (y i + lam i * z)).map
        (placeImage (y i) (lam i))).flatten.map (placeImage (-y 0 / lam 0) (lam 0)⁻¹))
      (((ofFn fun i => (ofFn (q i)).map (placeForm (y i) (lam i))).flatten ++ l).map
        (placeForm (-y 0 / lam 0) (lam 0)⁻¹)) =
      ⟨F, B, ∑ i, u i, fun j => let x := finSigmaFinEquiv.symm j
        ((lam x.1)⁻¹ * c x.1 x.2) • φ x.1 x.2, ∑ i, n i + l.length,
          Fin.append (fun j => let x := finSigmaFinEquiv.symm j
            placeForm (y x.1) (lam x.1) (q x.1 x.2)) l.get⟩ := by
  have h1 : placeImage 0 1 = id := funext placeImage_zero_one
  have h2 : placeForm 0 1 = id := funext placeForm_zero_one
  rw [h.1, h.2, neg_zero, zero_div, inv_one, h1, h2, map_id, map_id]
  simp only [map_ofFn]
  conv_lhs => rw [← ofFn_finSigmaFinEquiv, ← ofFn_finSigmaFinEquiv, ← ofFn_get l,
    ← ofFn_fin_append, EndProblem.ofLists_ofFn]
  congr 1
  refine funext₂ fun j z => ?_
  have h3 : (lam (finSigmaFinEquiv.symm j).1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hlam _).ne'
  simp only [Function.comp_apply, placeImage, mul_div_cancel₀ _ h3, add_sub_cancel, smul_smul,
    Pi.smul_apply]

/-- A chained problem with operators at its punctures. -/
private theorem Chain.filled_eq (G : Chain P) (E : ∀ i, Fin (P i).arity → EndOperator)
    {b : ∀ i, Fin (P i).arity → ℝ} {a : Fin G.arity → ℝ}
    (ha : ∀ l, b (G.source l).1 (G.source l).2 = a l) {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B : ℂ → Vec →L[ℝ] Vec} {φ : ∀ i, Fin (P i).unknowns → ℂ → Vec} {top : EndOperator} {n : ℕ}
    (S : Fin n → (ℂ → Vec) → ℝ) (ε : ℝ) : let R := G.problem a F B φ
    let D := R.filled top S (fun l => (E (G.source l).1 (G.source l).2).toProblem) ε
    D = ⟨D.frame, D.potential, R.unknowns, R.image, n + (chainCaps P E b (ε ^ 2)).length,
      Fin.append S (chainCaps P E b (ε ^ 2)).get⟩ := by
  intro R D
  have h1 : (ofFn fun l : Fin G.arity => (E (G.source l).1 (G.source l).2).toProblem.movedForms
      (R.puncture l) ε).flatten = chainCaps P E b (ε ^ 2) := by
    have h2 := G.flatten_ofFn_source fun x => (ofFn (E x.1 x.2).forms).map
      (placeForm (b x.1 x.2) (ε ^ 2))
    refine .trans (congrArg (fun f => (ofFn f).flatten) (funext fun l => ?_)) h2
    rw [map_ofFn, ha]
    refine congrArg ofFn (funext₂ fun k ξ => congrArg _ (funext fun z => ?_))
    rw [insertedPoint, Complex.real_smul]
    rfl
  have h2 : (ofFn fun l : Fin G.arity => (E (G.source l).1 (G.source l).2).toProblem.movedImages
      (R.puncture l) ε).flatten = [] :=
    flatten_eq_nil_iff.2 (forall_mem_ofFn_iff.2 fun l => ofFn_zero)
  refine (filled_eq_ofLists _ ε).trans (.trans (congrArg₂ (fun l L => EndProblem.ofLists D.frame
    D.potential (ofFn R.image ++ l) (ofFn S ++ L)) h2 h1) ?_)
  conv_lhs => rw [append_nil, ← ofFn_get (chainCaps P E b (ε ^ 2)), ← ofFn_fin_append,
    EndProblem.ofLists_ofFn]

variable {X : Fin (m + 1) → Finset ℂ} {e : Fin (m + 1) → EndOperator}
  {E : ∀ i, Fin (P i).arity → EndOperator} {r : ∀ i, Fin (P i).arity → Vec} {n : Fin (m + 1) → ℕ}
  {σ : Fin (m + 1) → ℤˣ}

/-- **The sign of a chained problem** is the product of the signs of its parts, up to that of the
order of the equations. -/
theorem Chain.exists_hasSign (G : Chain P) {f : ∀ i, Fin (n i) → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (h : ∀ i, (P i).IsSignedBy (X i) (e i) (E i) (r i)
      (fun j ξ => (f i j).sum fun z ℓ => ℓ (ξ z)) (σ i)) (hl : IsLinked P e E r)
    (hf : ∀ i j, ∀ z ∈ (f i j).support, z ∈ puncturedHalf (P i).puncture) :
    ∃ t₁ > 0, ∀ t ∈ Ioo 0 t₁, ∃ η > 0, ∀ (y lam : Fin (m + 1) → ℝ) (ρ : Fin m → ℝ)
      (b : ∀ i, Fin (P i).arity → ℝ) (a : Fin G.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
      (B : ℂ → Vec →L[ℝ] Vec) (φ : ∀ i, Fin (P i).unknowns → ℂ → Vec),
      G.IsChained X t η y lam ρ b a F B φ → let R := G.problem a F B φ
      let C l := E (G.source l).1 (G.source l).2
      (∃ k', R.HasIndex k') → R.HasEnds (e 0) C → R.IsRegular →
      ∀ Q : ∀ i, Fin (n i) → (ℂ → Vec) → ℝ,
        (∀ i j, IsNearForm η (f i j) (y i) (lam i) (Q i j)) →
        let S j := Q (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
        R.IsFramedBy S ∧ R.HasSign (e 0) C S
          ((∏ i, (-1) ^ (n i * ∑ l with (G.source l).1 < i, (C l).index)) * ∏ i, σ i) := by
  have htop := (h 0).isCap_top
  have hinj i : Function.Injective (P i).puncture := by
    obtain ⟨-, -, -, Φ, T, b, hΦ, -⟩ := (h i).exists_hasIndex
    exact hΦ.injective_puncture
  obtain ⟨δ₁, hδ₁, hchain⟩ := exists_hasSign_chain h hl
  obtain ⟨δ₂, hδ₂, hnear⟩ := htop.exists_hasSign_of_near_left
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (show 0 < min δ₁ (min δ₂ (1 / 2)) by positivity)
  rw [lt_min_iff, lt_min_iff] at hδ
  obtain ⟨N, A, M, η₁, hη₁, hchain⟩ := hchain δ ⟨hδ0, hδ.1⟩
  obtain ⟨η₂, A', M', hη₂, hnear⟩ := hnear δ ⟨hδ0, hδ.2.1⟩ N A M
  obtain ⟨κ, hκ, hlev⟩ := G.exists_isUnfolded h hl hinj hη₁
  obtain ⟨t₁, ht₁, hchain⟩ := hchain κ hκ
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  obtain ⟨η₃, hη₃, hlev⟩ := hlev t₁ ht₁ t ht
  -- bounds for the equations
  obtain ⟨⟨c, hc⟩, hc'⟩ := Finite.exists_ge fun x : Σ i, Σ j, (f i j).support =>
    (⟨‖f x.1 x.2.1 x.2.2‖, norm_pos_iff.2 (Finsupp.mem_support_iff.1 x.2.2.2)⟩ : Ioi (0 : ℝ))
  replace hc : 0 < c := hc
  replace hc' i j z (hz : z ∈ (f i j).support) : c ≤ ‖f i j z‖ := hc' ⟨i, j, z, hz⟩
  obtain ⟨⟨d, hd⟩, hd'⟩ := Finite.exists_ge
    fun x : Σ i, (Σ j, (f i j).support) × Fin (P i).arity =>
      (⟨‖(x.2.1.2 : ℂ) - (P x.1).puncture x.2.2‖,
        norm_pos_iff.2 (sub_ne_zero.2 ((hf _ _ _ x.2.1.2.2).2 _))⟩ : Ioi (0 : ℝ))
  replace hd : 0 < d := hd
  replace hd' i j z (hz : z ∈ (f i j).support) l : d ≤ ‖z - (P i).puncture l‖ :=
    hd' ⟨i, ⟨j, z, hz⟩, l⟩
  obtain ⟨L, hL⟩ := Finite.exists_le fun x : Σ i, Σ j, (f i j).support => ‖(x.2.2 : ℂ)‖
  obtain ⟨η₄, hη₄, hne⟩ := G.exists_forall_ne hl.pos hinj L hd
  have hη0 : 0 < min (min η₁ (η₂ * c)) (min η₃ η₄) := by positivity
  refine ⟨_, hη0, fun y lam ρ b a F B φ hG => ?_⟩
  intro R C hR hRends hreg Q hQ S
  have hη₁' : min (min η₁ (η₂ * c)) (min η₃ η₄) ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂' : min (min η₁ (η₂ * c)) (min η₃ η₄) ≤ η₂ * c :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hη₃' : min (min η₁ (η₂ * c)) (min η₃ η₄) ≤ η₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₄' : min (min η₁ (η₂ * c)) (min η₃ η₄) ≤ η₄ := (min_le_right _ _).trans (min_le_right _ _)
  generalize min (min η₁ (η₂ * c)) (min η₃ η₄) = η at hη0 hη₁' hη₂' hη₃' hη₄' hG hQ
  replace hne := hne η ⟨hη0, hη₄'⟩ hG
  choose g g' hgg' hg hg' hga using fun i j =>
    (hQ i j).exists_sum (hG.pos i).ne' hη₂.le hη₂' (hc' i j)
  choose bφ hbφ hφ using hG.image
  have himage i j : φ i j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
    have h1 := hRends.image_mem (hR.choose_spec.2.1 (finSigmaFinEquiv ⟨i, j⟩))
    dsimp only [R, problem] at h1
    rwa [Equiv.symm_apply_apply] at h1
  obtain ⟨ε₀, hε₀, hlev⟩ := hlev y lam ρ b a F B φ (hG.mono hη0 hη₃') hR hRends S
  have key ε (hε : ε ∈ Ioo 0 ε₀) : let D := R.filled (e 0) S (fun l => (C l).toProblem) ε
      D.IsPiece N A' M' δ ∧ D.IsComparable (e 0) (P 0).radial ∧ D.HasSign (e 0) (P 0).radial
        ((∏ i, (-1) ^ (n i * ∑ l with (G.source l).1 < i, (C l).index)) * ∏ i, σ i) := by
    intro D
    obtain ⟨hover, himg, K, hcut, hunf⟩ := hlev ε hε
    change Coefficients.cut (K 0) (D.frame, D.potential) _ = (D.frame, D.potential) at hcut
    have h0 := hchain y lam K b (ε ^ 2) (fun i j z => bφ i j • φ i j (y i + lam i * z))
      (D.frame, D.potential) hover.contDiff_frame hover.contDiffOn_potential hunf
      (fun i j z => ⟨(hφ i j z).1.trans hη₁', fun h => smul_eq_zero_of_right _ ((hφ i j z).2 h)⟩)
      fun i j => (discTargetSpace _).smul_mem _ (affine_mem_discTargets (himage i j) (hG.pos i) _)
    have h1 : Coefficients.zoom (D.frame, D.potential) (y 0) (lam 0) = (D.frame, D.potential) := by
      simp [Coefficients.zoom, hG.zero]
    simp only [ofLists_chain hG.zero hG.pos, h1, hcut, ← G.sum_index_eq] at h0
    obtain ⟨hcomp, hsign, hpiece⟩ := h0
    rw [show D = _ from G.filled_eq E hG.eq_puncture S ε]
    refine hnear hcomp (fun j => (discTargetSpace _).smul_mem _ (himage _ _)) hpiece hsign
      (fun j => ?_) fun i => ⟨g _ _, g' _ _, hgg' _ _, hg _ _, hg' _ _⟩
    have h2 : 0 < (lam (finSigmaFinEquiv.symm j).1)⁻¹ * bφ (finSigmaFinEquiv.symm j).1
      (finSigmaFinEquiv.symm j).2 := mul_pos (inv_pos.2 (hG.pos _)) (hbφ _ _)
    exact ⟨_, inv_pos.2 h2, (inv_smul_smul₀ h2.ne' _).symm⟩
  refine ⟨?_, (R.hasSign_iff_filled S _).2 ⟨ε₀, hε₀, fun ε hε => (key ε hε).2.2⟩⟩
  obtain ⟨k', hR⟩ := hR
  have hS : S = fun x ξ => (g' (finSigmaFinEquiv.symm x).1 (finSigmaFinEquiv.symm x).2).sum
    fun z ℓ => ℓ (ξ z) := funext₂ fun x ξ => hg' _ _ ξ
  rw [hS] at key ⊢
  refine .of_filled hR htop (r := fun l => r (G.source l).1 (G.source l).2)
    (fun l => (h _).isCap _) hRends hreg (fun x w hw => ?_) ⟨hδ0, hδ.2.2⟩
    ⟨ε₀, hε₀, fun ε hε => ⟨(key ε hε).2.1.isFramed, (key ε hε).1⟩⟩
  obtain ⟨z, hz, rfl⟩ := hga _ _ w hw
  refine ⟨?_, hne _ z (hL ⟨_, _, z, hz⟩) (hd' _ _ z hz)⟩
  show 0 ≤ (y _ + lam _ * z : ℂ).im
  simpa using mul_nonneg (hG.pos _).le (hf _ _ z hz).1

end DiscProblem

end KnotContact

end
