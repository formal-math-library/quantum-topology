/-
Framings read along linear maps which identify the admitted spaces.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.Framing

/-!
# Borders read along linear maps

Two linear maps may identify the admitted unknowns, right-hand sides and forms of two operators
without being bijective on the whole spaces. Then framings of one operator are framings of the other
one, with the same relative signs and transported signs.

## Main definitions

* `FarFloer.Taubes.IsReading F G b b'`: the border `b` is `b'` read along `F` and `G`.
* `FarFloer.Taubes.IsIdentification`: the linear maps identify the admitted spaces.

## Main results

* `FarFloer.Taubes.IsReading.isFraming`, `FarFloer.Taubes.IsReading.isFraming'`: framings.
* `FarFloer.Taubes.IsReading.relSign_eq`: relative signs.
* `FarFloer.Taubes.IsReading.transportSign`: transported signs.
-/

open Set
open SingularInstanton (Border TransportSign relSign IsLinearOn)

noncomputable section

namespace FarFloer.Taubes

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']

/-- The border `b` is the border `b'` read along the linear maps `F` and `G`. -/
def IsReading (F : U →ₗ[ℝ] U') (G : T →ₗ[ℝ] T') (b : Border U T) (b' : Border U' T') : Prop :=
  ∃ Q : U' → Fin b.n → ℝ, b' = ⟨b.m, b.n, fun j => G (b.ψ j), Q, b.M⟩ ∧ ∀ u, Q (F u) = b.Q u

/-- The linear maps `F` and `G` identify the admitted unknowns, right-hand sides and forms. -/
structure IsIdentification (F : U →ₗ[ℝ] U') (G : T →ₗ[ℝ] T') (U0 : Submodule ℝ U)
    (T0 : Submodule ℝ T) (Q0 : Set (U → ℝ)) (U0' : Set U') (T0' : Set T') (Q0' : Set (U' → ℝ)) :
    Prop where
  bijOn : BijOn F U0 U0'
  bijOn' : BijOn G T0 T0'
  image_eq : (fun q u => q (F u)) '' Q0' = Q0

variable {F : U →ₗ[ℝ] U'} {G : T →ₗ[ℝ] T'} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
  {Q0 : Set (U → ℝ)} {U0' : Set U'} {T0' : Set T'} {Q0' : Set (U' → ℝ)} {b b₀ b₁ c : Border U T}
  {b' b₀' b₁' c' : Border U' T'} {s : ℤ}

/-- Joined borders. -/
theorem IsReading.append (hb : IsReading F G b b') (hc : IsReading F G c c') :
    IsReading F G (b.append c) (b'.append c') := by
  obtain ⟨m, n, ψ, P, M⟩ := b
  obtain ⟨m', n', ψ', P', M'⟩ := c
  obtain ⟨Q, rfl, hQ⟩ := hb
  obtain ⟨Q', rfl, hQ'⟩ := hc
  refine ⟨fun u => Fin.append (Q u) (Q' u), ?_, fun u => congrArg₂ Fin.append (hQ u) (hQ' u)⟩
  refine congrArg (Sigma.mk (m + m')) (congrArg (Sigma.mk (n + n')) (congrArg (·, _)
    (funext fun j => ?_)))
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · exact (Fin.append_left _ _ j).trans (congrArg G (Fin.append_left _ _ j)).symm
  · exact (Fin.append_right _ _ j).trans (congrArg G (Fin.append_right _ _ j)).symm

section Solutions

variable (h : IsIdentification F G U0 T0 Q0 U0' T0' Q0') {D : U → T} {D' : U' → T'}
  (hD : ∀ u ∈ U0, D' (F u) = G (D u) ∧ (G (D u) ∈ T0' → D u ∈ T0)) {μ ν : ℕ} {ψ : Fin μ → T}
  {Q : U → Fin ν → ℝ} {Q' : U' → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ} (hψ : ∀ j, ψ j ∈ T0)
  (hQ : ∀ u, Q' (F u) = Q u) {w : T} (hw : w ∈ T0) (y : Fin ν → ℝ)
include h hD hψ hQ hw

private theorem extend_iff {u : U} (hu : u ∈ U0) (p : Fin μ → ℝ) :
    Border.extend D' (fun j => G (ψ j)) Q' M (F u, p) = (G w, y) ↔
      Border.extend D ψ Q M (u, p) = (w, y) := by
  have h1 : ∑ j, p j • ψ j ∈ T0 := T0.sum_mem fun j _ => T0.smul_mem _ (hψ j)
  simp only [Border.extend, Prod.mk.injEq, (hD u hu).1, hQ, ← map_smul, ← map_sum, ← map_add]
  refine and_congr_left fun _ => ⟨fun h2 => ?_, congrArg G⟩
  have h3 : G (D u) = G (w - ∑ j, p j • ψ j) := by rw [map_sub, ← h2, map_add, add_sub_cancel_right]
  have h4 := (hD u hu).2 (h3 ▸ h.bijOn'.mapsTo (T0.sub_mem hw h1))
  exact h.bijOn'.injOn (T0.add_mem h4 h1) hw h2

private theorem existsUnique_iff :
    (∃! x : U' × (Fin μ → ℝ), x.1 ∈ U0' ∧ Border.extend D' (fun j => G (ψ j)) Q' M x = (G w, y)) ↔
      ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (w, y) := by
  constructor
  · rintro ⟨⟨u', p⟩, ⟨hu', hx⟩, h1⟩
    obtain ⟨u, hu, rfl⟩ := h.bijOn.surjOn hu'
    refine ⟨(u, p), ⟨hu, (extend_iff h hD hψ hQ hw y hu p).1 hx⟩, fun z hz => ?_⟩
    have h2 := Prod.ext_iff.1 (h1 (F z.1, z.2)
      ⟨h.bijOn.mapsTo hz.1, (extend_iff h hD hψ hQ hw y hz.1 z.2).2 hz.2⟩)
    exact Prod.ext (h.bijOn.injOn hz.1 hu h2.1) h2.2
  · rintro ⟨⟨u, p⟩, ⟨hu, hx⟩, h1⟩
    refine ⟨(F u, p), ⟨h.bijOn.mapsTo hu, (extend_iff h hD hψ hQ hw y hu p).2 hx⟩, ?_⟩
    rintro ⟨z', p'⟩ ⟨hz', hz⟩
    obtain ⟨z, hz0, rfl⟩ := h.bijOn.surjOn hz'
    exact congrArg (fun x : U × (Fin μ → ℝ) => (F x.1, x.2))
      (h1 (z, p') ⟨hz0, (extend_iff h hD hψ hQ hw y hz0 p').1 hz⟩)

private theorem solve_eq
    (h1 : ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (w, y)) :
    Border.solve D' U0' (fun j => G (ψ j)) Q' M (G w, y) =
      (F (Border.solve D U0 ψ Q M (w, y)).1, (Border.solve D U0 ψ Q M (w, y)).2) := by
  obtain ⟨h2, h3⟩ := Border.solve_spec h1.exists
  exact Border.solve_eq ((existsUnique_iff h hD hψ hQ hw y).2 h1)
    ⟨h.bijOn.mapsTo h2, (extend_iff h hD hψ hQ hw y h2 _).2 h3⟩

omit hψ hQ hw in
private theorem compMatrix_eq {ψ ψ' : Fin μ → T} {Q Q' : U → Fin ν → ℝ} {P P' : U' → Fin ν → ℝ}
    {M M' : Matrix (Fin ν) (Fin μ) ℝ} (hψ : ∀ j, ψ j ∈ T0) (hψ' : ∀ j, ψ' j ∈ T0)
    (hP : ∀ u, P (F u) = Q u) (hP' : ∀ u, P' (F u) = Q' u) (h1 : ∀ w ∈ T0, ∀ y : Fin ν → ℝ,
      ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ' Q' M' x = (w, y)) :
    Border.compMatrix D' U0' (fun j => G (ψ j)) (fun j => G (ψ' j)) P P' M M' =
      Border.compMatrix D U0 ψ ψ' Q Q' M M' := by
  ext l k
  simp only [Border.compMatrix, Matrix.of_apply]
  rcases k with j | i
  · have h2 := T0.sub_mem (hψ j) (hψ' j)
    have h3 := solve_eq h hD hψ' hP' h2 0 (h1 _ h2 0)
    rw [map_sub] at h3
    simp only [Sum.elim_inl, h3, hP, hP']
  · have h3 := solve_eq h hD hψ' hP' T0.zero_mem (Pi.single i 1) (h1 _ T0.zero_mem _)
    rw [map_zero] at h3
    simp only [Sum.elim_inr, h3, hP, hP']

end Solutions

variable (h : IsIdentification F G U0 T0 Q0 U0' T0' Q0')
include h

/-- Each border with admitted vectors can be read. -/
theorem IsIdentification.exists_isReading (hb : ∀ j, b'.ψ j ∈ T0') :
    ∃ b, IsReading F G b b' ∧ ∀ j, b.ψ j ∈ T0 := by
  choose ψ hψ hψ' using fun j => h.bijOn'.surjOn (hb j)
  exact ⟨⟨b'.m, b'.n, ψ, fun u => b'.Q (F u), b'.M⟩, ⟨b'.Q, congrArg (Sigma.mk b'.m)
    (congrArg (Sigma.mk b'.n) (congrArg (·, _) (funext fun j => (hψ' j).symm))), fun _ => rfl⟩, hψ⟩

/-- Each border with admitted forms is read from another one. -/
theorem IsIdentification.exists_isReading' (hb : ∀ i, (fun u => b.Q u i) ∈ Q0) :
    ∃ b', IsReading F G b b' ∧ ∀ i, (fun u => b'.Q u i) ∈ Q0' := by
  choose q hq hq' using fun i => h.image_eq.ge (hb i)
  exact ⟨⟨b.m, b.n, fun j => G (b.ψ j), fun u i => q i u, b.M⟩,
    ⟨fun u i => q i u, rfl, fun u => funext fun i => congrFun (hq' i) u⟩, hq⟩

section Framing

variable {D : U → T} {D' : U' → T'} (hD : ∀ u ∈ U0, D' (F u) = G (D u) ∧ (G (D u) ∈ T0' → D u ∈ T0))
include hD

/-- A border **read from a framing** is a framing. -/
theorem IsReading.isFraming (hb : IsReading F G b b') (hψ : ∀ j, b.ψ j ∈ T0)
    (hb' : b'.IsFraming D' U0' T0' Q0') : b.IsFraming D U0 T0 Q0 := by
  obtain ⟨Q, rfl, hQ⟩ := hb
  obtain ⟨-, h1, h2, h3, h4⟩ := hb'
  refine ⟨hψ, fun i => h.image_eq.le ⟨_, h1 i, funext fun u => congrFun (hQ u) i⟩,
    fun u hu v hv => ?_, fun a u hu => ?_, fun w hw y => ?_⟩
  · rw [← hQ, ← hQ, ← hQ, map_add]
    exact h2 _ (h.bijOn.mapsTo hu) _ (h.bijOn.mapsTo hv)
  · rw [← hQ, ← hQ, map_smul]
    exact h3 a _ (h.bijOn.mapsTo hu)
  · exact (existsUnique_iff h hD hψ hQ hw y).1 (h4 _ (h.bijOn'.mapsTo hw) y)

/-- A border **which reads as a framing** is a framing. -/
theorem IsReading.isFraming' (hb : IsReading F G b b') (hQ : ∀ i, (fun u => b'.Q u i) ∈ Q0')
    (hbf : b.IsFraming D U0 T0 Q0) : b'.IsFraming D' U0' T0' Q0' := by
  obtain ⟨Q, rfl, hQb⟩ := hb
  obtain ⟨h1, -, h2, h3, h4⟩ := hbf
  refine ⟨fun j => h.bijOn'.mapsTo (h1 j), hQ, fun u' hu' v' hv' => ?_, fun a u' hu' => ?_,
    fun w' hw' y => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := h.bijOn.surjOn hu'
    obtain ⟨v, hv, rfl⟩ := h.bijOn.surjOn hv'
    show Q (F u + F v) = Q (F u) + Q (F v)
    rw [← map_add, hQb, hQb, hQb]
    exact h2 u hu v hv
  · obtain ⟨u, hu, rfl⟩ := h.bijOn.surjOn hu'
    show Q (a • F u) = a • Q (F u)
    rw [← map_smul, hQb, hQb]
    exact h3 a u hu
  · obtain ⟨w, hw, rfl⟩ := h.bijOn'.surjOn hw'
    exact (existsUnique_iff h hD h1 hQb hw y).2 (h4 w hw y)

/-- **Relative signs** do not change. -/
theorem IsReading.relSign_eq (hb : IsReading F G b b') (hc : IsReading F G c c')
    (hbf : b.IsFraming D U0 T0 Q0) (hcf : c.IsFraming D U0 T0 Q0)
    (hb' : b'.IsFraming D' U0' T0' Q0') (hc' : c'.IsFraming D' U0' T0' Q0') :
    relSign D' U0' T0' Q0' b' c' = relSign D U0 T0 Q0 b c := by
  obtain ⟨P, rfl, hP⟩ := hb
  obtain ⟨R, rfl, hR⟩ := hc
  by_cases hi : b.n + c.m = c.n + b.m
  swap
  · exact (if_neg fun h => hi h.2.2).trans (if_neg fun h => hi h.2.2).symm
  refine (if_pos ⟨hb', hc', hi⟩).trans (Eq.trans ?_ (if_pos ⟨hbf, hcf, hi⟩).symm)
  have hψ (d : Border U T) (hd : ∀ j, d.ψ j ∈ T0) (μ : ℕ) (j : Fin μ) : d.padψ μ j ∈ T0 := by
    unfold Border.padψ
    split
    exacts [hd _, T0.zero_mem]
  have hGψ (d : Border U T) (Q : U' → Fin d.n → ℝ) (μ : ℕ) :
      Border.padψ ⟨d.m, d.n, fun j => G (d.ψ j), Q, d.M⟩ μ = fun j => G (d.padψ μ j) := by
    funext j
    change (if h : (j : ℕ) < d.m then G (d.ψ ⟨j, h⟩) else 0) =
      G (if h : (j : ℕ) < d.m then d.ψ ⟨j, h⟩ else 0)
    split <;> simp
  have hQ (d : Border U T) (Q : U' → Fin d.n → ℝ) (hQ : ∀ u, Q (F u) = d.Q u) (ν : ℕ) (u : U) :
      Border.padQ ⟨d.m, d.n, fun j => G (d.ψ j), Q, d.M⟩ ν (F u) = d.padQ ν u := by
    funext i
    change (if h : (i : ℕ) < d.n then Q (F u) ⟨i, h⟩ else 0) = _
    rw [hQ]
    rfl
  have key (μ ν : ℕ) (hμ : μ = c.m + b.m) (hν : ν = c.n + b.m) (w : T) (hw : w ∈ T0)
      (y : Fin ν → ℝ) : ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧
        Border.extend D (c.padψ μ) (c.padQ ν) (c.padM μ ν) x = (w, y) := by
    subst hμ hν
    exact hcf.existsUnique_pad b.m hw y
  refine congrArg (fun A : Matrix (Fin (b.m + c.m) ⊕ Fin (b.n + c.m)) _ ℝ =>
    (SignType.sign A.det : ℤ)) (Eq.trans ?_ (compMatrix_eq h hD (hψ b hbf.1 _) (hψ c hcf.1 _)
      (hQ b P hP _) (hQ c R hR _) (key _ _ (add_comm _ _) hi)))
  exact congrArg₂ (fun ψ ψ' => Border.compMatrix D' U0' ψ ψ' _ _ _ _) (hGψ b P _) (hGψ c R _)

end Framing

private theorem isLinearOn {D : U → T} {D' : U' → T'}
    (hD : ∀ u ∈ U0, D' (F u) = G (D u) ∧ (G (D u) ∈ T0' → D u ∈ T0)) (hl : IsLinearOn D U0 T0) :
    IsLinearOn D' U0' T0' := by
  obtain ⟨⟨E, hE, hlin⟩, -⟩ := hl
  obtain rfl : E = U0 := SetLike.coe_injective hE
  refine ⟨⟨E.map F, h.bijOn.image_eq, ?_, ?_⟩, T0.map G, h.bijOn'.image_eq⟩
  · rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
    show D' (F u + F v) = D' (F u) + D' (F v)
    rw [← map_add, (hD u hu).1, (hD v hv).1, (hD _ (E.add_mem hu hv)).1, ← map_add]
    exact congrArg G (hlin.map_add ⟨u, hu⟩ ⟨v, hv⟩)
  · rintro a ⟨_, u, hu, rfl⟩
    show D' (a • F u) = a • D' (F u)
    rw [← map_smul, (hD u hu).1, (hD _ (E.smul_mem a hu)).1, ← map_smul]
    exact congrArg G (hlin.map_smul a ⟨u, hu⟩)

private theorem continuousOn_solve {D : ℝ → U → T} {D' : ℝ → U' → T'} {I : Set ℝ}
    (hD : ∀ t ∈ I, ∀ u ∈ U0, D' t (F u) = G (D t u) ∧ (G (D t u) ∈ T0' → D t u ∈ T0))
    (hb : IsReading F G b b') (hbf : ∀ t ∈ I, b.IsFraming (D t) U0 T0 Q0)
    (hc : ∀ w ∈ T0, ∀ y : Fin b.n → ℝ,
      ContinuousOn (fun t => (Border.solve (D t) U0 b.ψ b.Q b.M (w, y)).2) I ∧ ∀ q ∈ Q0,
        ContinuousOn (fun t => q (Border.solve (D t) U0 b.ψ b.Q b.M (w, y)).1) I) :
    ∀ w ∈ T0', ∀ y : Fin b'.n → ℝ,
      ContinuousOn (fun t => (Border.solve (D' t) U0' b'.ψ b'.Q b'.M (w, y)).2) I ∧ ∀ q ∈ Q0',
        ContinuousOn (fun t => q (Border.solve (D' t) U0' b'.ψ b'.Q b'.M (w, y)).1) I := by
  obtain ⟨P, rfl, hP⟩ := hb
  intro w' hw' y
  obtain ⟨w, hw, rfl⟩ := h.bijOn'.surjOn hw'
  obtain ⟨h1, h2⟩ := hc w hw y
  have h3 (t : ℝ) (ht : t ∈ I) :=
    solve_eq h (hD t ht) (hbf t ht).1 hP hw y ((hbf t ht).2.2.2.2 w hw y)
  exact ⟨h1.congr fun t ht => congrArg Prod.snd (h3 t ht), fun q hq =>
    (h2 _ (h.image_eq.le ⟨q, hq, rfl⟩)).congr fun t ht => congrArg (fun x => q x.1) (h3 t ht)⟩

/-- **Transported signs** do not change. -/
theorem IsReading.transportSign {D : ℝ → U → T} {D' : ℝ → U' → T'}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U0, D' t (F u) = G (D t u) ∧ (G (D t u) ∈ T0' → D t u ∈ T0))
    (h₀ : IsReading F G b₀ b₀') (h₁ : IsReading F G b₁ b₁') (hQ₀ : ∀ i, (fun u => b₀'.Q u i) ∈ Q0')
    (hQ₁ : ∀ i, (fun u => b₁'.Q u i) ∈ Q0') (hb₀ : b₀.IsFraming (D 0) U0 T0 Q0)
    (hb₁ : b₁.IsFraming (D 1) U0 T0 Q0) (hs : TransportSign D U0 T0 Q0 b₀ b₁ s) :
    TransportSign D' U0' T0' Q0' b₀' b₁' s := by
  obtain ⟨hl, N, r, g, hr₀, hr₁, hm, hg, hc, rfl⟩ := hs
  have hr (i : Fin (N + 2)) : r i ∈ Icc (0 : ℝ) 1 :=
    ⟨hr₀.symm.trans_le (hm.monotone (Fin.zero_le i)), (hm.monotone (Fin.le_last i)).trans_eq hr₁⟩
  have hle (i : Fin (N + 1)) : r i.castSucc ≤ r i.succ := hm.monotone Fin.castSucc_lt_succ.le
  have hD' (i : Fin (N + 1)) (t : ℝ) (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :=
    hD t ⟨(hr _).1.trans ht.1, ht.2.trans (hr _).2⟩
  choose g' hg' hQ' using fun i => h.exists_isReading' (hg i _ (left_mem_Icc.2 (hle i))).2.1
  have hgf (i : Fin (N + 1)) (t : ℝ) (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :=
    (hg' i).isFraming' h (hD' i t ht) (hQ' i) (hg i t ht)
  refine ⟨fun t ht => isLinearOn h (hD t ht) (hl t ht), N, r, g', hr₀, hr₁, hm, hgf,
    fun i => continuousOn_solve h (hD' i) (hg' i) (hg i) (hc i), ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (r (Fin.castSucc 0)) (r (Fin.succ (0 : Fin (N + 1)))) :=
    ⟨hr₀.le, (hr _).1⟩
  have h1 : (1 : ℝ) ∈ Icc (r (Fin.last N).castSucc) (r (Fin.last N).succ) := ⟨(hr _).2, hr₁.ge⟩
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (h₀.relSign_eq h (hD' 0 0 h0) (hg' 0) hb₀ (hg 0 0 h0)
    (h₀.isFraming' h (hD' 0 0 h0) hQ₀ hb₀) (hgf 0 0 h0)) (Finset.prod_congr rfl fun i _ => ?_))
      ((hg' _).relSign_eq h (hD' _ 1 h1) h₁ (hg _ 1 h1) hb₁ (hgf _ 1 h1)
        (h₁.isFraming' h (hD' _ 1 h1) hQ₁ hb₁))
  have h2 : r i.succ.castSucc ∈ Icc (r i.castSucc.castSucc) (r i.castSucc.succ) :=
    right_mem_Icc.2 (hle i.castSucc)
  have h3 := left_mem_Icc.2 (hle i.succ)
  exact (hg' _).relSign_eq h (hD _ (hr _)) (hg' _) (hg _ _ h2) (hg _ _ h3) (hgf _ _ h2) (hgf _ _ h3)

end FarFloer.Taubes
