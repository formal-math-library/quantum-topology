import Canon.Lemmas.GroupTheory.RFRS.Coxeter
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Denumerable

/-!
# Residually finite rationally solvable chains

A group has a rational chain when it has a descending sequence of normal subgroups of finite index
with trivial intersection, in which an element of one term that every real character of that term
kills lies in the next term. This is the RFRS condition of Agol. The property passes to every
group that embeds in a group that has it, and the even subgroup of a right-angled Coxeter group on
countably many generators, properly coloured by finitely many colours, has it.

## Main results

* `Group.HasRationalChain.of_injective`
* `Group.HasRationalChain.of_stages`: the normal cores repair a chain that is not normal.
* `SimpleGraph.hasRationalChain_evenSubgroup`
-/

universe u

namespace Group

variable (G : Type*) [Group G]

/-- A descending chain of finite-index normal subgroups with trivial intersection, such that an
element killed by all real characters of one term lies in the next. -/
def HasRationalChain : Prop :=
  ∃ N : ℕ → Subgroup G, N 0 = ⊤ ∧ Antitone N ∧ (∀ n, (N n).Normal) ∧ (∀ n, (N n).FiniteIndex) ∧
    (∀ x, (∀ n, x ∈ N n) → x = 1) ∧
    ∀ n, ∀ x : N n, (∀ χ : N n →* Multiplicative ℝ, χ x = 1) → (x : G) ∈ N (n + 1)

variable {G}

/-- Normal cores turn a chain that need not be normal into a rational chain. -/
theorem HasRationalChain.of_stages (N : ℕ → Subgroup G) (h₀ : N 0 = ⊤) (hanti : Antitone N)
    (hfin : ∀ n, (N n).FiniteIndex) (hsep : ∀ x, (∀ n, x ∈ N n) → x = 1)
    (hstep : ∀ n, ∀ x : N n, (∀ χ : N n →* Multiplicative ℝ, χ x = 1) → (x : G) ∈ N (n + 1)) :
    HasRationalChain G := by
  refine ⟨fun n => (N n).normalCore, ?_, ?_, fun n => inferInstance, fun n => ?_, ?_, ?_⟩
  · exact top_unique fun x _ g => h₀ ▸ Subgroup.mem_top _
  · exact fun m n hmn x hx g => hanti hmn (hx g)
  · have := hfin n
    exact inferInstance
  · exact fun x hx => hsep x fun n => (N n).normalCore_le (hx n)
  · intro n x hx g
    let conjHom : (N n).normalCore →* N n :=
      MonoidHom.mk' (fun y => ⟨g * y * g⁻¹, y.2 g⟩) fun a b =>
        Subtype.ext (by simp [mul_assoc])
    exact hstep n (conjHom x) fun χ => hx (χ.comp conjHom)

/-- A group embedded in a group with a rational chain has one. -/
theorem HasRationalChain.of_injective {H : Type*} [Group H] {f : H →* G}
    (hf : Function.Injective f) (hG : HasRationalChain G) : HasRationalChain H := by
  obtain ⟨N, h₀, hanti, hnormal, hfin, hsep, hstep⟩ := hG
  refine ⟨fun n => (N n).comap f, by simp [h₀], fun m n h => Subgroup.comap_mono (hanti h),
    fun n => (hnormal n).comap f, fun n => ?_, fun x hx => hf ?_, fun n x hx => ?_⟩
  · have := hfin n
    exact ⟨fun h => by
      rw [Subgroup.index_comap] at h
      have := hnormal n
      exact Subgroup.FiniteIndex.index_ne_zero (H := N n)
        (zero_dvd_iff.1 (h ▸ Subgroup.relIndex_dvd_index_of_normal (N n) f.range))⟩
  · rw [map_one]
    exact hsep (f x) hx
  · refine hstep n ⟨f (x : H), x.2⟩ fun χ => ?_
    exact hx (χ.comp (MonoidHom.mk' (fun y : (N n).comap f => (⟨f (y : H), y.2⟩ : N n))
      fun a b => Subtype.ext (map_mul f (a : H) b)))

end Group

namespace SimpleGraph

variable {S : Type u} (D : SimpleGraph S) {Col : Type*} (θ : S → Col)
  (hθ : ∀ s t, D.Adj s t → θ s ≠ θ t)

include hθ

open Classical in
/-- Double once, so that one more step of the given word moves, if its tail already moves. -/
noncomputable def ChamberSystem.advance (P : D.ChamberSystem) : List S → D.ChamberSystem
  | [] => P
  | c :: ω =>
    if P.Free ω ∧ P.act (D.cox.simple c) (P.act (D.cox.wordProd ω) P.base) =
        P.act (D.cox.wordProd ω) P.base then
      P.double θ hθ c ((P.pos (P.act (D.cox.wordProd ω) P.base))⁻¹ * D.cox.simple c *
        P.pos (P.act (D.cox.wordProd ω) P.base))
    else P

/-- Advancing keeps the paths that never rest. -/
theorem ChamberSystem.free_advance (P : D.ChamberSystem) (l : List S) {ω : List S}
    (h : P.Free ω) : (ChamberSystem.advance D θ hθ P l).Free ω := by
  cases l with
  | nil => exact h
  | cons c ρ =>
    simp only [ChamberSystem.advance]
    split_ifs
    exacts [(P.free_double θ hθ h).1, h]

/-- Advancing along a word whose tail moves makes the whole word move. -/
theorem ChamberSystem.free_advance_cons (P : D.ChamberSystem) (c : S) {ω : List S}
    (h : P.Free ω) : (ChamberSystem.advance D θ hθ P (c :: ω)).Free (c :: ω) := by
  simp only [ChamberSystem.advance]
  split_ifs with hc
  · exact P.free_double_cons θ hθ h hc.2
  · refine ⟨h, fun e => hc ⟨h, ?_⟩⟩
    rwa [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply] at e

theorem ChamberSystem.advance_stab_le (P : D.ChamberSystem) (l : List S) :
    (ChamberSystem.advance D θ hθ P l).stab ≤ P.stab := by
  cases l with
  | nil => exact le_rfl
  | cons c ρ =>
    simp only [ChamberSystem.advance]
    split_ifs
    exacts [P.double_stab_le θ _ _ hθ, le_rfl]

/-- The even subgroup of a properly coloured right-angled Coxeter group has a rational chain
(Agol's theorem on right-angled Coxeter groups). -/
theorem hasRationalChain_evenSubgroup [Countable S] [Finite Col] :
    Group.HasRationalChain (D.evenSubgroup θ) := by
  have : Nonempty (List S) := ⟨[]⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (List S)
  let P : ℕ → D.ChamberSystem := fun n => Nat.rec ChamberSystem.trivial
    (fun n Q => ChamberSystem.advance D θ hθ Q (e n.unpair.1)) n
  have hanti : Antitone fun n => (P n).stab :=
    antitone_nat_of_succ_le fun n => (P n).advance_stab_le D θ hθ _
  have hfree : ∀ ω, ∃ N, ∀ n, N ≤ n → (P n).Free ω := by
    intro ω
    induction ω with
    | nil => exact ⟨0, fun _ _ => True.intro⟩
    | cons c ω ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨i, hi⟩ := he (c :: ω)
      refine ⟨Nat.pair i N + 1, fun n hn => ?_⟩
      induction n, hn using Nat.le_induction with
      | base =>
        change (ChamberSystem.advance D θ hθ (P (Nat.pair i N)) _).Free _
        rw [Nat.unpair_pair, hi]
        exact (P _).free_advance_cons D θ hθ c (hN _ (Nat.right_le_pair i N))
      | succ n _ ih => exact (P n).free_advance D θ hθ _ ih
  refine Group.HasRationalChain.of_stages (fun n => (P n).stab.subgroupOf (D.evenSubgroup θ))
    (top_unique fun _ _ => rfl) (fun m n h => Subgroup.comap_mono (hanti h)) (fun n => @Subgroup.instFiniteIndex_subgroupOf _ _ (P n).stab (D.evenSubgroup θ)
      (ChamberSystem.finiteIndex_stab (P n)))
    (fun x hx => ?_) fun n x hx => ?_
  · obtain ⟨ω, hω⟩ := D.coxeterMatrix.toCoxeterSystem.wordProd_surjective (x : _)
    by_contra hne
    obtain ⟨N, hN⟩ := hfree ω
    refine (P N).not_mem_stab (hN N le_rfl) (fun h => hne (Subtype.ext ?_)) (hω ▸ hx N)
    rw [← hω, h, Subgroup.coe_one]
  · change ((x : D.evenSubgroup θ) : D.coxeterMatrix.Group) ∈
      (ChamberSystem.advance D θ hθ (P n) (e n.unpair.1)).stab
    generalize e n.unpair.1 = l
    rcases l with _ | ⟨c, ρ⟩
    · exact x.2
    simp only [ChamberSystem.advance]
    split_ifs
    · let f : ↥((P n).stab.subgroupOf (D.evenSubgroup θ)) →*
          ↥(D.evenSubgroup θ ⊓ (P n).stab) :=
        MonoidHom.mk' (fun y => ⟨(y : D.evenSubgroup θ), (y : D.evenSubgroup θ).2, y.2⟩)
          fun _ _ => rfl
      exact (P n).mem_double_stab θ _ _ hθ le_rfl (x := f x) fun χ => hx (χ.comp f)
    · exact x.2

end SimpleGraph
