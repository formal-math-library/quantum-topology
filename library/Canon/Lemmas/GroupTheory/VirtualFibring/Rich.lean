/-
Rich sets of real characters along a chain of subgroups.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Valuation
import Mathlib.Topology.Algebra.Monoid

/-!
# Rich sets of characters

Along a descending chain `G 0 ≥ G 1 ≥ …` restriction maps the characters of one term to those of
the next.  Following Kielak, an open set of characters of `G 0` is rich over `O` when its closure
contains `O`, and an open set of characters of `G (n + 1)` is rich when the interior of its closure
contains the restrictions of a rich set of characters of `G n`.

## Main results

* `VirtualFibring.Rich.inter`, `VirtualFibring.Rich.inter_of_forall_mem`
* `VirtualFibring.Rich.comap_conj`
* `VirtualFibring.Rich.glue`, `VirtualFibring.Rich.exists_tail`: splitting off the first step.
* `VirtualFibring.Rich.restrict_mem_closure`: classes restrict into the closure of a rich set.
* `VirtualFibring.dense_setOf_separated`: generic characters separate finitely many cosets of the
  common kernel.
-/

open Set Topology

namespace VirtualFibring

variable {Γ : Type*} [Group Γ]

/-- Restriction of a character to a smaller subgroup. -/
def RealChars.restrict {K H : Subgroup Γ} (h : K ≤ H) (ψ : RealChars H) : RealChars K :=
  ⟨fun g => ψ.1 ⟨g, h g.2⟩, fun a b => ψ.2 ⟨a, h a.2⟩ ⟨b, h b.2⟩⟩

theorem RealChars.continuous_restrict {K H : Subgroup Γ} (h : K ≤ H) :
    Continuous (RealChars.restrict h) :=
  Continuous.subtype_mk
    (continuous_pi fun g : K =>
      Continuous.comp (continuous_apply (A := fun _ : H => ℝ) (⟨g, h g.2⟩ : H))
        continuous_subtype_val) fun ψ => (RealChars.restrict h ψ).2

theorem RealChars.charEval_restrict {K H : Subgroup Γ} (h : K ≤ H) (ψ : RealChars H) {g : Γ}
    (hg : g ∈ K) : charEval (RealChars.restrict h ψ) g = charEval ψ g := by
  rw [charEval_of_mem _ hg, charEval_of_mem ψ (h hg)]
  rfl

/-- The character composed with conjugation by an element normalising the subgroup. -/
def RealChars.conj {H : Subgroup Γ} (g : Γ) (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (ψ : RealChars H) :
    RealChars H :=
  ⟨fun h => ψ.1 ⟨g * h * g⁻¹, hg h h.2⟩, fun a b => by
    rw [← ψ.map_mul]
    exact congrArg ψ.1 (Subtype.ext (by simp [mul_assoc]))⟩

theorem RealChars.continuous_conj {H : Subgroup Γ} (g : Γ) (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) :
    Continuous (RealChars.conj g hg) :=
  Continuous.subtype_mk
    (continuous_pi fun h : H =>
      Continuous.comp (continuous_apply (A := fun _ : H => ℝ) (⟨g * h * g⁻¹, hg h h.2⟩ : H))
        continuous_subtype_val) fun ψ => (RealChars.conj g hg ψ).2

/-- Conjugation by an element of the subgroup fixes every character. -/
theorem RealChars.conj_eq_self {H : Subgroup Γ} {g : Γ} (hg : g ∈ H)
    (hn : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (ψ : RealChars H) : RealChars.conj g hn ψ = ψ := by
  refine Subtype.ext (funext fun h => ?_)
  show ψ.1 ⟨g * h * g⁻¹, _⟩ = _
  rw [show (⟨g * h * g⁻¹, hn h h.2⟩ : H) = ⟨g, hg⟩ * h * (⟨g, hg⟩ : H)⁻¹ from rfl, ψ.map_mul,
    ψ.map_mul, ψ.map_inv]
  ring

theorem RealChars.conj_conj {H : Subgroup Γ} {a b : Γ} (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ H)
    (hb : ∀ h ∈ H, b * h * b⁻¹ ∈ H) (hab : ∀ h ∈ H, a * b * h * (a * b)⁻¹ ∈ H)
    (ψ : RealChars H) :
    RealChars.conj b hb (RealChars.conj a ha ψ) = RealChars.conj (a * b) hab ψ :=
  Subtype.ext (funext fun h => congrArg ψ.1 (Subtype.ext (by simp [mul_assoc])))

theorem inter_interior_closure_subset {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) :
    interior (closure U) ∩ interior (closure V) ⊆ interior (closure (U ∩ V)) := by
  refine interior_maximal (fun x hx => ?_) (isOpen_interior.inter isOpen_interior)
  rw [mem_closure_iff]
  intro W hW hxW
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff.1 (interior_subset hx.1)
    (W ∩ interior (closure V)) (hW.inter isOpen_interior) ⟨hxW, hx.2⟩
  obtain ⟨z, hz, hzV⟩ := mem_closure_iff.1 (interior_subset hy.2) (W ∩ U) (hW.inter hU) ⟨hy.1, hyU⟩
  exact ⟨z, hz.1, hz.2, hzV⟩

theorem subset_closure_inter {X : Type*} [TopologicalSpace X] {O U V : Set X} (hO : IsOpen O)
    (hU : IsOpen U) (h : O ⊆ closure U) (h' : O ⊆ closure V) :
    O ⊆ closure (U ∩ V) :=
  fun _ hx => interior_subset (inter_interior_closure_subset hU
    ⟨interior_maximal h hO hx, interior_maximal h' hO hx⟩)

variable {G : ℕ → Subgroup Γ}

/-- An open set of characters of the `n`-th term that is rich over the set `O` of characters of the
first. -/
def Rich (hG : Antitone G) (O : Set (RealChars (G 0))) : ∀ n, Set (RealChars (G n)) → Prop
  | 0, U => IsOpen U ∧ O ⊆ closure U
  | n + 1, U => IsOpen U ∧ ∃ V, Rich hG O n V ∧
      RealChars.restrict (hG n.le_succ) '' V ⊆ interior (closure U)

variable {hG : Antitone G} {O : Set (RealChars (G 0))}

theorem Rich.isOpen : ∀ {n} {U : Set (RealChars (G n))}, Rich hG O n U → IsOpen U
  | 0, _, h => h.1
  | _ + 1, _, h => h.1

theorem Rich.mono_base {O' : Set (RealChars (G 0))} (hO : O' ⊆ O) :
    ∀ {n} {U : Set (RealChars (G n))}, Rich hG O n U → Rich hG O' n U
  | 0, _, h => ⟨h.1, hO.trans h.2⟩
  | _ + 1, _, ⟨hU, V, hV, hVU⟩ => ⟨hU, V, hV.mono_base hO, hVU⟩

/-- Restricting a rich set gives a rich set at the next level. -/
theorem Rich.succ {n : ℕ} {U : Set (RealChars (G n))} (h : Rich hG O n U)
    {W : Set (RealChars (G (n + 1)))} (hW : IsOpen W)
    (hUW : MapsTo (RealChars.restrict (hG n.le_succ)) U W) : Rich hG O (n + 1) W :=
  ⟨hW, U, h, image_subset_iff.2 fun _ hψ =>
    interior_maximal subset_closure hW (hUW hψ)⟩

theorem Rich.inter (hO : IsOpen O) :
    ∀ {n} {U U' : Set (RealChars (G n))}, Rich hG O n U → Rich hG O n U' → Rich hG O n (U ∩ U')
  | 0, _, _, h, h' => ⟨h.1.inter h'.1, subset_closure_inter hO h.1 h.2 h'.2⟩
  | _ + 1, _, _, ⟨hU, V, hV, hVU⟩, ⟨hU', V', hV', hVU'⟩ =>
    ⟨hU.inter hU', V ∩ V', hV.inter hO hV', fun _ ⟨ψ, hψ, e⟩ =>
      inter_interior_closure_subset hU ⟨hVU ⟨ψ, hψ.1, e⟩, hVU' ⟨ψ, hψ.2, e⟩⟩⟩

/-- A rich set stays rich when cut down to an open set that contains the restrictions of a set
whose closure contains the base. -/
theorem Rich.inter_of_forall_mem (hO : IsOpen O) {C : Set (RealChars (G 0))}
    (hOC : O ⊆ closure C) :
    ∀ {n} {U W : Set (RealChars (G n))}, Rich hG O n U → IsOpen W →
      (∀ ψ ∈ C, RealChars.restrict (hG (Nat.zero_le n)) ψ ∈ W) → Rich hG O n (U ∩ W)
  | 0, U, W, h, hW, hCW =>
    have h' := subset_closure_inter hO h.1 h.2 hOC
    ⟨h.1.inter hW, h'.trans (closure_mono fun ψ hψ => ⟨hψ.1, hCW ψ hψ.2⟩)⟩
  | n + 1, U, W, ⟨hU, V, hV, hVU⟩, hW, hCW => by
    refine ⟨hU.inter hW, V ∩ RealChars.restrict (hG n.le_succ) ⁻¹' W,
      hV.inter_of_forall_mem hO hOC (hW.preimage (RealChars.continuous_restrict _))
        fun ψ hψ => hCW ψ hψ, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    refine inter_interior_closure_subset hU ⟨hVU ⟨ψ, hψ.1, rfl⟩, ?_⟩
    exact interior_maximal subset_closure hW hψ.2

/-- Rich sets stay rich under conjugation by elements of the first term. -/
theorem Rich.comap_conj (hn : ∀ n, NormalisedBy (G n) (G 0)) {g : Γ} (hg : g ∈ G 0) :
    ∀ {n} {U : Set (RealChars (G n))}, Rich hG O n U →
      Rich hG O n (RealChars.conj g (hn n g hg) ⁻¹' U)
  | 0, U, h => by
    have e : RealChars.conj g (hn 0 g hg) ⁻¹' U = U := by
      ext ψ
      rw [mem_preimage, RealChars.conj_eq_self hg]
    rw [e]
    exact h
  | n + 1, U, ⟨hU, V, hV, hVU⟩ => by
    have hinv : g⁻¹ ∈ G 0 := (G 0).inv_mem hg
    refine ⟨hU.preimage (RealChars.continuous_conj _ _), _, hV.comap_conj hn hg, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    have h1 : RealChars.conj g (hn (n + 1) g hg) (RealChars.restrict (hG n.le_succ) ψ) ∈
        interior (closure U) := hVU ⟨_, hψ, rfl⟩
    -- conjugation is a homeomorphism
    let e : RealChars (G (n + 1)) ≃ₜ RealChars (G (n + 1)) :=
      { toFun := RealChars.conj g (hn (n + 1) g hg)
        invFun := RealChars.conj g⁻¹ (hn (n + 1) g⁻¹ hinv)
        left_inv := fun φ => by
          rw [RealChars.conj_conj _ _ (by simp)]
          exact Subtype.ext (funext fun h => congrArg φ.1 (Subtype.ext (by simp)))
        right_inv := fun φ => by
          rw [RealChars.conj_conj _ _ (by simp)]
          exact Subtype.ext (funext fun h => congrArg φ.1 (Subtype.ext (by simp)))
        continuous_toFun := RealChars.continuous_conj _ _
        continuous_invFun := RealChars.continuous_conj _ _ }
    show RealChars.restrict (hG n.le_succ) ψ ∈ interior (closure (e ⁻¹' U))
    rw [← e.preimage_closure, ← e.preimage_interior]
    exact h1

/-- Every class of the first term restricts into the closure of a rich set. -/
theorem Rich.restrict_mem_closure :
    ∀ {n} {U : Set (RealChars (G n))}, Rich hG O n U →
      ∀ φ ∈ O, RealChars.restrict (hG (Nat.zero_le n)) φ ∈ closure U
  | 0, _, h, φ, hφ => h.2 hφ
  | n + 1, U, ⟨_, V, hV, hVU⟩, φ, hφ => by
    have h2 : RealChars.restrict (hG n.le_succ) (RealChars.restrict (hG (Nat.zero_le n)) φ) ∈
        closure (RealChars.restrict (hG n.le_succ) '' V) :=
      image_closure_subset_closure_image (RealChars.continuous_restrict _)
        ⟨_, hV.restrict_mem_closure φ hφ, rfl⟩
    exact closure_minimal (hVU.trans interior_subset) isClosed_closure h2

section Tail

/-- The chain without its first term. -/
theorem antitone_tail (hG : Antitone G) : Antitone fun k => G (k + 1) :=
  fun _ _ h => hG (Nat.succ_le_succ h)

/-- A rich set for the chain without its first term gives one for the chain. -/
theorem Rich.glue {V₀ : Set (RealChars (G 0))} (hV₀ : IsOpen V₀) (hOV : O ⊆ closure V₀)
    {V₁ : Set (RealChars (G 1))}
    (hVV : RealChars.restrict (hG (Nat.zero_le 1)) '' V₀ ⊆ interior (closure V₁)) :
    ∀ {n} {U : Set (RealChars (G (n + 1)))},
      Rich (G := fun k => G (k + 1)) (antitone_tail hG) V₁ n U → Rich hG O (n + 1) U
  | 0, _, h => ⟨h.1, V₀, ⟨hV₀, hOV⟩,
      hVV.trans (interior_mono (closure_minimal h.2 isClosed_closure))⟩
  | _ + 1, _, ⟨hU, V, hV, hVU⟩ => ⟨hU, V, hV.glue hV₀ hOV hVV, hVU⟩

/-- Splitting off the first step of a rich set. -/
theorem Rich.exists_tail :
    ∀ {n} {U : Set (RealChars (G (n + 1)))}, Rich hG O (n + 1) U →
      ∃ (V₀ : Set (RealChars (G 0))) (V₁ : Set (RealChars (G 1))), IsOpen V₀ ∧ O ⊆ closure V₀ ∧
        IsOpen V₁ ∧ RealChars.restrict (hG (Nat.zero_le 1)) '' V₀ ⊆ interior (closure V₁) ∧
        Rich (G := fun k => G (k + 1)) (antitone_tail hG) V₁ n U
  | 0, U, ⟨hU, V, ⟨hV, hOV⟩, hVU⟩ => ⟨V, U, hV, hOV, hU, hVU, hU, subset_closure⟩
  | _ + 1, _, ⟨hU, _, hV, hVU⟩ => by
    obtain ⟨V₀, V₁, h0, h0', h1, h2, h3⟩ := hV.exists_tail
    exact ⟨V₀, V₁, h0, h0', h1, h2, hU, _, h3, hVU⟩

end Tail

/-- Characters that separate finitely many pairs of elements in distinct cosets of the common
kernel form an open dense set. -/
theorem dense_setOf_separated {H : Subgroup Γ} (P : Finset (Γ × Γ))
    (hP : ∀ p ∈ P, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1⁻¹ * p.2 ∉ charRadical H) :
    IsOpen {ψ : RealChars H | ∀ p ∈ P, charEval ψ p.1 ≠ charEval ψ p.2} ∧
      Dense {ψ : RealChars H | ∀ p ∈ P, charEval ψ p.1 ≠ charEval ψ p.2} := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hP
    obtain ⟨ho, hd⟩ := ih hP.2
    have e : {ψ : RealChars H | ∀ q ∈ insert p P, charEval ψ q.1 ≠ charEval ψ q.2} =
        {ψ | charEval ψ p.1 ≠ charEval ψ p.2} ∩
          {ψ | ∀ q ∈ P, charEval ψ q.1 ≠ charEval ψ q.2} := by
      ext ψ
      simp
    have hop : IsOpen {ψ : RealChars H | charEval ψ p.1 ≠ charEval ψ p.2} :=
      isOpen_ne_fun (continuous_charEval _) (continuous_charEval _)
    rw [e]
    refine ⟨hop.inter ho, Dense.inter_of_isOpen_left ?_ hd hop⟩
    obtain ⟨⟨h1, h2, hrad⟩, -⟩ := hP
    rw [mem_charRadical_iff, not_forall] at hrad
    obtain ⟨χ, hχ⟩ := hrad
    have hχne : charEval χ p.1 ≠ charEval χ p.2 := fun h => hχ ⟨H.mul_mem (H.inv_mem h1) h2, by
      rw [show (⟨p.1⁻¹ * p.2, _⟩ : H) = (⟨p.1, h1⟩ : H)⁻¹ * ⟨p.2, h2⟩ from rfl, χ.map_mul,
        χ.map_inv, ← charEval_of_mem χ h1, ← charEval_of_mem χ h2, h, neg_add_cancel]⟩
    intro ψ
    by_cases hψ : charEval ψ p.1 = charEval ψ p.2
    swap
    · exact subset_closure hψ
    let line : ℝ → RealChars H := fun t => ⟨fun g => ψ.1 g + t * χ.1 g, fun a b => by
      dsimp only
      rw [ψ.2, χ.2]; ring⟩
    have hline : Continuous line :=
      (continuous_pi fun g => continuous_const.add (continuous_id.mul continuous_const)).subtype_mk _
    have h0 : line 0 = ψ := Subtype.ext (funext fun g => by simp [line])
    rw [← h0]
    refine map_mem_closure hline (show (0 : ℝ) ∈ closure {(0 : ℝ)}ᶜ by
      rw [closure_compl_singleton]; exact mem_univ _) fun t ht => ?_
    show charEval (line t) p.1 ≠ charEval (line t) p.2
    rw [charEval_of_mem _ h1, charEval_of_mem _ h2]
    intro he
    simp only [line, ← charEval_of_mem ψ h1, ← charEval_of_mem ψ h2, ← charEval_of_mem χ h1,
      ← charEval_of_mem χ h2, hψ, add_right_inj] at he
    exact hχne (mul_left_cancel₀ ht he)

end VirtualFibring
