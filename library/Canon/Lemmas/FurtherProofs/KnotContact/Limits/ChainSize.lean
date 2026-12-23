/-
The discs that limits which are chains see.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ChainPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DiscSize

/-!
# Sizes of the discs of a chain

Discs that converge to a chain see no discs but those of the chain, from places that do not move
apart from them.  So discs that they see from different places are together at most as large as the
discs of the sequence.

## Main definition

* `KnotContact.Compactness.ChainLimit.comp`: the limit of a subsequence.

## Main result

* `KnotContact.Compactness.ChainLimit.hasSizeBound`: the discs that are seen.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- Sizes of discs are not negative. -/
theorem IsEndDisc.size_nonneg {κ : Type*} [Fintype κ] (h : IsSetting 𝒯 L R V) {T : Target}
    (hT : T ∈ 𝒯) {b : κ → ℝ} {c : ι} {e : κ → ι} {w : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) :
    0 ≤ V.size c - ∑ i, V.size (e i) := by
  by_cases hne : Fintype.card κ = 1 → ∑ i, V.action (e i) < V.action c
  · exact (hw.size_pos h hT hne).le
  · push Not at hne
    rw [V.size_sub_sum, hne.1, sub_eq_zero.2 (hne.2.antisymm (hw.sum_action_le h hT))]
    exact le_rfl

namespace ChainLimit

variable {k m : ℕ} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}

section

variable {T : ℕ → Target} (s : ChainLimit 𝒯 L R V m T a u c e)

/-- What the ends of the discs of a chain have together. -/
theorem sum_levels {M : Type*} [AddCommGroup M] (S : ι → M) :
    ∑ j, (S ((Fin.cons c s.chord : Fin (m + 1) → ι) j) -
      ∑ i, S ((Sum.elim (fun i : {i // s.level i = j} => e i)
        fun i : {i : Fin m // i.castSucc = j} => s.chord i) i)) = S c - ∑ i, S (e i) := by
  have h1 : ∑ j, ∑ i : {i // s.level i = j}, S (e i) = ∑ i, S (e i) :=
    Fintype.sum_fiberwise s.level fun i => S (e i)
  have h2 : ∑ j, ∑ i : {i : Fin m // i.castSucc = j}, S (s.chord i) = ∑ i, S (s.chord i) :=
    Fintype.sum_fiberwise Fin.castSucc fun i => S (s.chord i)
  simp only [Finset.sum_sub_distrib, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib, h1, h2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  abel

/-- The same chain is the limit of a subsequence. -/
def comp {φ : ℕ → ℕ} (hφ : StrictMono φ) : ChainLimit 𝒯 L R V m T a u c e where
  __ := s
  index n := s.index (φ n)
  strictMono_index := s.strictMono_index.comp hφ
  place n := s.place (φ n)
  unit n := s.unit (φ n)
  factor n := s.factor (φ n)
  radius n := s.radius (φ n)
  tendsto_target l := (s.tendsto_target l).comp hφ.tendsto_atTop
  tendstoChain :=
    { pos := ⟨fun n => s.tendstoChain.pos.1 (φ n), fun n => s.tendstoChain.pos.2 (φ n)⟩
      tendsto_radius := fun l => ⟨(s.tendstoChain.tendsto_radius l).1.comp hφ.tendsto_atTop,
        (s.tendstoChain.tendsto_radius l).2.comp hφ.tendsto_atTop⟩
      tendsto := fun l => (s.tendstoChain.tendsto l).comp hφ.tendsto_atTop }

end

variable {T : Target} (s : ChainLimit 𝒯 L R V m (fun _ => T) a u c e)

/-- The sizes of the discs of a chain. -/
private def levelSize (j : Fin (m + 1)) : ℝ ×ₗ ℤ :=
  V.size ((Fin.cons c s.chord : Fin (m + 1) → ι) j) -
    ∑ i, V.size ((Sum.elim (fun i : {i // s.level i = j} => e i)
      fun i : {i : Fin m // i.castSucc = j} => s.chord i) i)

/-- **What a place sees** is a disc of the chain. -/
private theorem exists_level (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hu : ∀ n, IsEndDisc T L R V (a n) c e (u n)) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {T₀ : Target} {W : HalfMap} {d : ℝ ×ₗ ℤ}
    (hW : IsSizedDisc 𝒯 T₀ L R V W d) {g : ℕ → SL(2, ℝ)} {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hTp : TendstoTarget (fun n => T.scale (p n)⁻¹) T₀)
    (hlim : Tendsto (fun n => (U (s.index n)).move (g n) (p n)) atTop (𝓝 W)) :
    ∃ (φ : ℕ → ℕ) (j : Fin (m + 1)) (g₀ : SL(2, ℝ)), StrictMono φ ∧
      Tendsto (fun n => (s.levelPlace (φ n) j)⁻¹ * g (φ n)) atTop (𝓝 g₀) ∧ d = s.levelSize j := by
  obtain ⟨hT₀, hd, m₀, b₀, c₀, e₀, w₀, hw₀, rfl, hW⟩ := hW
  have hW' z : W z ∈ punctured := hW z ▸ hw₀.snd_ne_zero z
  choose W₁ hW₁ using fun j => (s.isEndDisc j).exists_halfMap
  have hW₁' j z : W₁ j z ∈ punctured := hW₁ j z ▸ (s.isEndDisc j).snd_ne_zero z
  have hpos n j := (s.tendstoChain.pos.1 n j).2
  by_cases hg : ∀ j, Tendsto (fun n => (s.levelPlace n j)⁻¹ * g n) atTop (cocompact SL(2, ℝ))
  · -- a disc seen apart from the chain is a cylinder without energy
    obtain rfl := s.eq_one_of_tendsto_cocompact h hU hw₀ hW hp hlim hg
    rw [V.size_sub_sum, ← toLex_zero, Prod.Lex.toLex_lt_toLex] at hd
    refine absurd ?_ (by simpa using hd : ∑ i, V.action (e₀ i) < V.action c₀).not_ge
    have h₁ := h.isFamily.sum_energy_le h.isLagrangianCone (α := Option (Fin (m + 1)))
      (U := fun n => U (s.index n)) (T := fun _ => T) (W := fun j => j.elim W W₁)
      (T'' := fun j => j.elim T₀ s.target) (g := fun n j => j.elim (g n) (s.levelPlace n))
      (s := fun n j => j.elim (p n) (s.factor n)) (fun n => hT)
      (fun n => (hu _).isCurve_toComplex (hU _)) ?_ ?_ ?_ ?_ ?_
    · obtain ⟨h₂, h₃⟩ := hw₀.energy_toComplex hW h hT₀
      have h₄ j := (s.isEndDisc j).energy_toComplex (hW₁ j) h (s.mem_target j)
      have h₅ n := (hu n).energy_toComplex (hU n) h hT
      have h₆ := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sub_nonneg.2 (h₄ j).1
      simp only [Fintype.sum_option, Option.elim, h₃, fun j => (h₄ j).2, fun n => (h₅ n).2,
        liminf_const] at h₁
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sub_nonneg.2 (h₄ j).1,
        ← ENNReal.ofReal_add (sub_nonneg.2 h₂) h₆,
        ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (h₅ 0).1), s.sum_levels] at h₁
      linarith
    · rintro n (_ | j)
      exacts [hp n, hpos n j]
    · rintro (_ | j)
      exacts [hTp, s.tendsto_target j]
    · rintro (_ | j)
      exacts [hW', hW₁' j]
    · rintro (_ | j)
      exacts [hlim, s.tendsto_move hU (hW₁ j)]
    · rintro (_ | j) (_ | j') hj
      · exact absurd rfl hj
      · exact tendsto_cocompact_symm (hg j')
      · exact hg j
      · exact s.tendsto_levelPlace fun h => hj (congrArg some h)
  push Not at hg
  obtain ⟨j, hj⟩ := hg
  obtain ⟨φ, hφ, g₀, p₀, hp₀, h₁, h₂, rfl⟩ := exists_tendsto_of_not_cocompact
    (fun n => div_pos (hp n) (hpos n j)) (hW₁' j) hW' (s.tendsto_move hU (hW₁ j))
    (hlim.congr fun n => by
      rw [HalfMap.move_move, mul_inv_cancel_left, div_mul_cancel₀ _ (hpos n j).ne']) hj
  refine ⟨φ, j, g₀, hφ, h₁, (s.isEndDisc j).size_eq h (s.mem_target j) hT₀ hp₀ ?_ hw₀
    (g := g₀) fun z => (hW z).symm.trans ?_⟩
  · refine ((s.tendsto_target j).comp hφ.tendsto_atTop).eqOn_weight
      (h.isFamily.contDiffOn_weight _ (s.mem_target j)) (h₂.inv₀ hp₀.ne') (inv_ne_zero hp₀.ne') ?_
      (h.isFamily.contDiffOn_weight _ hT₀)
    refine (congrArg (TendstoTarget · T₀) (funext fun n => ?_)).mpr (hTp.comp hφ.tendsto_atTop)
    have h3 := (hpos (φ n) j).ne'
    rw [Target.scale_scale]
    congr 1
    field_simp
  · rw [← hW₁]
    rfl

/-- **Discs that a chain sees** from different places are together at most as large as the discs of
the sequence. -/
theorem hasSizeBound (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hu : ∀ n, IsEndDisc T L R V (a n) c e (u n)) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) : HasSizeBound 𝒯 T L R V (fun n => U (s.index n))
      (V.size c - ∑ i, V.size (e i)) := by
  classical
  intro φ α _ T' W d g p hφ hW hp hT' hlim hg
  obtain ⟨ψ, hψ, hall⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ (j : Fin (m + 1)) (g₀ : SL(2, ℝ)),
      Tendsto (fun n => (s.levelPlace (φ (ψ n)) j)⁻¹ * g (ψ n) i) atTop (𝓝 g₀) ∧
        d i = s.levelSize j := by
    suffices h1 : ∀ t : Finset α, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i ∈ t, ∃ (j : Fin (m + 1))
        (g₀ : SL(2, ℝ)), Tendsto (fun n => (s.levelPlace (φ (ψ n)) j)⁻¹ * g (ψ n) i) atTop (𝓝 g₀) ∧
          d i = s.levelSize j from by simpa using h1 Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert i t _ ih =>
      obtain ⟨ψ, hψ, ih⟩ := ih
      have hψ' := hψ.tendsto_atTop
      obtain ⟨χ, j, g₀, hχ, h1, h2⟩ := (s.comp (hφ.comp hψ)).exists_level h hT hu hU (hW i)
        (fun n => hp (ψ n) i) ((hT' i).comp hψ') ((hlim i).comp hψ')
      refine ⟨ψ ∘ χ, hψ.comp hχ, fun i' hi' => ?_⟩
      obtain rfl | hi' := Finset.mem_insert.1 hi'
      · exact ⟨j, g₀, h1, h2⟩
      · obtain ⟨j, g₀, h1, h2⟩ := ih i' hi'
        exact ⟨j, g₀, h1.comp hχ.tendsto_atTop, h2⟩
  choose l g₀ hg₀ hd using hall
  have hl : Function.Injective l := fun i j hij => by
    by_contra hne
    refine (tendsto_cocompact_iff_smul.1 ((hg i j hne).comp hψ.tendsto_atTop)).not_tendsto
      (disjoint_nhds_cocompact (((g₀ i)⁻¹ * g₀ j) • I)).symm
      ((((hg₀ i).inv.mul (hg₀ j)).smul_const I).congr fun n => ?_)
    rw [hij]
    simp [mul_assoc]
  have h1 : ∑ j, s.levelSize j = V.size c - ∑ i, V.size (e i) := s.sum_levels V.size
  simp only [hd, ← h1]
  rw [← Finset.sum_image (f := s.levelSize) (g := l) fun i _ j _ hij => hl hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
    (s.isEndDisc j).size_nonneg h (s.mem_target j)

end ChainLimit

end KnotContact.Compactness

end
