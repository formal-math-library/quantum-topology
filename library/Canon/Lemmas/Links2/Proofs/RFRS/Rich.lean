/-
Rich sets of real characters in the proofs on virtual fibring and the official ones.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Rich
import Canon.Lemmas.Links2.Proofs.CharacterValuation.Valuation
import Canon.Lemmas.Links2.Proofs.GroupTheory.RFRS
import Canon.Lemmas.Links2.RFRS.GenericCharacter

/-!
# Rich sets of characters in two versions

Both versions follow a descending chain of groups, and rich sets are open in both.  At the first
level a rich set officially contains the irrational characters.  In the proofs there is any set `O`
of characters in their place, and only the closure of a rich set contains it.  So a set is rich over
`O` in the proofs exactly when the official definition applies to it with some other set, whose
closure contains `O`, in place of the irrational characters.  The irrational characters of a
countable group are dense.  Thus officially rich sets are rich in the proofs over all characters.

## Main results

* `rich_iff`: what the rich sets of the proofs are.
* `rich_of_isRich`: a set which is officially rich is rich in the proofs.
* `exists_rich_not_isRich`: the converse fails.
-/

open Set Topology
open Published2.RFRS VirtualFibring

namespace Published2.Links.RFRS

open Published2.Links.CharacterValuation (charEquiv)

attribute [local instance] characterTopology

variable {Γ : Type*} [Group Γ] {G : ℕ → Subgroup Γ}

/-- The real characters of a subgroup, as functions and as homomorphisms, form the same space. -/
def charHomeomorph (H : Subgroup Γ) : RealChars H ≃ₜ (H →* Multiplicative ℝ) where
  toEquiv := charEquiv H
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := continuous_induced_dom.subtype_mk _

/-- The irrational characters of a countable group are dense. -/
theorem dense_isIrrational {H : Type*} [Group H] [Countable H] :
    Dense {φ : H →* Multiplicative ℝ | IsIrrational φ} := by
  refine (dense_character_forall_ne_one (S := {h : H | ∃ ψ : H →* Multiplicative ℝ, ψ h ≠ 1})
    fun _ h => h).mono fun φ hφ h h0 => mem_rationalKernel_iff.2 fun ψ => ?_
  by_contra h1
  exact hφ h ⟨ψ, h1⟩ h0

/-- The official rich sets, with any set `O` of characters of the first term in place of the
irrational ones. -/
def IsRichOver (hF : ∀ i, G (i + 1) ≤ G i) (O : Set (G 0 →* Multiplicative ℝ)) :
    ∀ n, Set (G n →* Multiplicative ℝ) → Prop
  | 0, U => IsOpen U ∧ O ⊆ U
  | n + 1, U => IsOpen U ∧
      IsRichOver hF O n {φ | φ.comp (Subgroup.inclusion (hF n)) ∈ interior (closure U)}

/-- The official rich sets are rich over the irrational characters. -/
theorem isRich_iff {hF : ∀ i, G (i + 1) ≤ G i} :
    ∀ {n : ℕ} {U : Set (G n →* Multiplicative ℝ)},
      IsRich hF n U ↔ IsRichOver hF {φ | IsIrrational φ} n U
  | 0, _ => Iff.rfl
  | n + 1, _ => and_congr_right fun _ => isRich_iff (n := n)

/-- The characters whose restrictions are interior points of the closure of a set form an open
set. -/
private theorem isOpen_interior_closure (hF : ∀ i, G (i + 1) ≤ G i) {n : ℕ}
    (U : Set (G (n + 1) →* Multiplicative ℝ)) :
    IsOpen {φ : G n →* Multiplicative ℝ |
      φ.comp (Subgroup.inclusion (hF n)) ∈ interior (closure U)} :=
  isOpen_interior.preimage <| continuous_induced_rng.2 <| continuous_pi fun k =>
    (continuous_apply (Subgroup.inclusion (hF n) k)).comp continuous_induced_dom

/-- An open set which contains a rich one is rich. -/
private theorem isRichOver_mono {hF : ∀ i, G (i + 1) ≤ G i} {O : Set (G 0 →* Multiplicative ℝ)} :
    ∀ {n} {U V : Set (G n →* Multiplicative ℝ)}, IsOpen V → U ⊆ V → IsRichOver hF O n U →
      IsRichOver hF O n V
  | 0, _, _, hV, h, hU => ⟨hV, hU.2.trans h⟩
  | n + 1, _, V, hV, h, hU => ⟨hV, isRichOver_mono (n := n) (isOpen_interior_closure hF V)
      (fun _ hφ => interior_mono (closure_mono h) hφ) hU.2⟩

/-- The characters whose restrictions are interior points of the closure of a set. -/
private theorem image_preimage_restrict (hG : Antitone G) {n : ℕ}
    (U : Set (RealChars (G (n + 1)))) :
    charHomeomorph (G n) '' (RealChars.restrict (hG n.le_succ) ⁻¹' interior (closure U)) =
      {φ | φ.comp (Subgroup.inclusion (hG n.le_succ)) ∈
        interior (closure (charHomeomorph (G (n + 1)) '' U))} := by
  rw [← Homeomorph.image_closure, ← Homeomorph.image_interior]
  ext φ
  obtain ⟨ψ, rfl⟩ := (charHomeomorph (G n)).surjective φ
  rw [(charHomeomorph (G n)).injective.mem_set_image]
  exact ((charHomeomorph (G (n + 1))).injective.mem_set_image).symm

/-- **The rich sets of the proofs** over a set of characters, at every level of every descending
chain, are the sets to which the official definition applies with some other set, whose closure
contains the given one, in place of the irrational characters. -/
theorem rich_iff (hG : Antitone G) (O : Set (RealChars (G 0))) :
    ∀ (n : ℕ) (U : Set (RealChars (G n))), Rich hG O n U ↔ ∃ O', O ⊆ closure O' ∧
      IsRichOver (fun i => hG i.le_succ) (charHomeomorph (G 0) '' O') n (charHomeomorph (G n) '' U)
  | 0, U => ⟨fun ⟨hU, h⟩ => ⟨U, h, (charHomeomorph (G 0)).isOpen_image.2 hU, subset_rfl⟩,
      fun ⟨O', h, hU, h'⟩ => ⟨(charHomeomorph (G 0)).isOpen_image.1 hU, h.trans
        (closure_mono ((image_subset_image_iff (charHomeomorph (G 0)).injective).1 h'))⟩⟩
  | n + 1, U => by
    constructor
    · rintro ⟨hU, V, hV, hVU⟩
      obtain ⟨O', h, h'⟩ := (rich_iff hG O n V).1 hV
      refine ⟨O', h, (charHomeomorph (G (n + 1))).isOpen_image.2 hU,
        isRichOver_mono (n := n) (isOpen_interior_closure (fun i => hG i.le_succ) _) ?_ h'⟩
      rw [← image_preimage_restrict hG]
      exact image_mono (image_subset_iff.1 hVU)
    · rintro ⟨O', h, hU, h'⟩
      refine ⟨(charHomeomorph (G (n + 1))).isOpen_image.1 hU, _, (rich_iff hG O n _).2 ⟨O', h, ?_⟩,
        image_preimage_subset _ _⟩
      rw [image_preimage_restrict hG]
      exact h'

/-- A set of characters to which the official definition applies with a set `O` in place of the
irrational characters is rich over `O` in the proofs. -/
theorem rich_of_isRichOver (hG : Antitone G) {O : Set (RealChars (G 0))} {n : ℕ}
    {U : Set (RealChars (G n))} (h : IsRichOver (fun i => hG i.le_succ)
      (charHomeomorph (G 0) '' O) n (charHomeomorph (G n) '' U)) :
    Rich hG O n U :=
  (rich_iff hG O n U).2 ⟨O, subset_closure, h⟩

/-- A set of characters which is officially rich is rich in the proofs over the set of all
characters, if the first term is countable. -/
theorem rich_of_isRich [Countable (G 0)] (hG : Antitone G) {n : ℕ} {U : Set (RealChars (G n))}
    (h : IsRich (fun i => hG i.le_succ) n (charHomeomorph (G n) '' U)) : Rich hG univ n U := by
  refine (rich_iff hG univ n U).2 ⟨charHomeomorph (G 0) ⁻¹' {φ | IsIrrational φ}, ?_, ?_⟩
  · rw [← (charHomeomorph (G 0)).preimage_closure, dense_isIrrational.closure_eq, preimage_univ]
  · rw [image_preimage_eq _ (charHomeomorph (G 0)).surjective]
    exact isRich_iff.1 h

/-- The converse fails: the characters of the integers that do not send the generator to `1` are
dense, so they are rich at the first level in the proofs, but not officially, since an irrational
character is missing. -/
theorem exists_rich_not_isRich :
    ∃ (hG : Antitone fun _ : ℕ => (⊤ : Subgroup (Multiplicative ℤ)))
      (U : Set (RealChars (⊤ : Subgroup (Multiplicative ℤ)))), Rich hG univ 0 U ∧
        ¬ IsRich (F := fun _ => ⊤) (fun i => hG i.le_succ) 0 (charHomeomorph ⊤ '' U) := by
  let g : (⊤ : Subgroup (Multiplicative ℤ)) := ⟨.ofAdd 1, Subgroup.mem_top _⟩
  have hc : Continuous fun ψ : RealChars (⊤ : Subgroup (Multiplicative ℤ)) => ψ.1 g :=
    (continuous_apply g).comp continuous_subtype_val
  refine ⟨antitone_const, {ψ | ψ.1 g ≠ 1}, ⟨isOpen_ne.preimage hc, fun ψ _ => ?_⟩, fun h => ?_⟩
  · let f (t : ℝ) : RealChars (⊤ : Subgroup (Multiplicative ℤ)) :=
      ⟨fun h => ψ.1 h + t * (h.1.toAdd : ℤ), fun a b => by
        simp only [ψ.2, Subgroup.coe_mul, toAdd_mul, Int.cast_add]
        ring⟩
    have hf : Continuous f := (continuous_pi fun h => by fun_prop).subtype_mk _
    have h0 : f 0 = ψ := Subtype.ext (funext fun h => by simp [f])
    rw [← h0]
    refine map_mem_closure hf (dense_compl_singleton (1 - ψ.1 g) 0) fun t ht h => ht ?_
    have h1 : ψ.1 g + t * ((1 : ℤ) : ℝ) = 1 := h
    rw [Int.cast_one, mul_one] at h1
    exact eq_sub_of_add_eq' h1
  · let φ : (⊤ : Subgroup (Multiplicative ℤ)) →* Multiplicative ℝ :=
      (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)).comp (Subgroup.subtype ⊤)
    obtain ⟨ψ, hψ, h1⟩ := h.2 φ fun x hx => by
      have h0 : ((x.1.toAdd : ℤ) : ℝ) = 0 := hx
      exact (show x = 1 from Subtype.ext (Int.cast_eq_zero.1 h0)) ▸ one_mem _
    exact hψ ((congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 g)).trans Int.cast_one)

end Published2.Links.RFRS
