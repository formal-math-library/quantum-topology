/-
The signs of the blocks of closed nets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ExchangedSigns

/-!
# The signs of blocks

A half with words up to the base points in the necks is a block of closed nets.  The signs of these
nets are products of a sign of the block and a sign of the other blocks.

## Main definitions

* `FurtherProofs.PropertyP.MixedPiece.Content`: solutions on a half with words.
* `FurtherProofs.PropertyP.netSign`: the signs of the nets.
* `FurtherProofs.PropertyP.IsSlot`: the signs of the nets with a given block.

## Main results

* `FurtherProofs.PropertyP.exists_forall_isSlot`: the sign of a block.
* `FurtherProofs.PropertyP.HasWordSigns.isSlot`: the blocks of a net.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

open MarkedHalf WordBlock

section Content

variable {ϑ K I ι R : Type} {N : I → Type} {E : R → Type}

/-- The solutions on a half `p` with words which lead to the base point `k₀`. -/
abbrev MixedPiece.Content {E : Type} (κ : E → I × ℤˣ) (p : MixedPiece ϑ (fun e => N (κ e).1) K)
    (a : ∀ i, NetPiece ϑ (N i) ℤˣ K) (k₀ : K) : Type :=
  {z : p.solutions × ∀ e, List (a (κ e).1).solutions // p.IsCut κ a k₀ z.1 z.2}

variable (ρ : ι → I) (η : (Σ r, E r) ≃ ι × ℤˣ)
  (p : ∀ r, MixedPiece ϑ (fun e : E r => N (ρ (η ⟨r, e⟩).1)) K)
  {a t : ∀ i, NetPiece ϑ (N i) ℤˣ K} {τ : ∀ i, K ≃ (t i).solutions} {s : ℝ≥0} {k₀ : K}

/-- The words in the necks of a net. -/
def netWords (x : ∀ r, (p r).Content (endPlace ρ η r) a k₀) (j : ι × ℤˣ) :
    List (a (ρ j.1)).solutions :=
  Equiv.piCongrLeft (fun j : ι × ℤˣ => List (a (ρ j.1)).solutions) η (fun z => (x z.1).1.2 z.2) j

/-- The sign of a net which is cut. -/
def netSign (S : (∀ r, (p r).solutions) → (∀ i, List (a (ρ i)).solutions) → ℤ)
    (x : ∀ r, (p r).Content (endPlace ρ η r) a k₀) : ℤ :=
  S (fun r => (x r).1.1) fun i => netWords ρ η p x (i, 1) ++ netWords ρ η p x (i, -1)

variable {ρ η p} {x : ∀ r, (p r).Content (endPlace ρ η r) a k₀} {U : Ultrafilter ℝ}
    {S : (∀ r, (p r).solutions) → (∀ i, List (a (ρ i)).solutions) → ℤ}

theorem netWords_apply (r : R) (e : E r) : netWords ρ η p x (η ⟨r, e⟩) = (x r).1.2 e :=
  Equiv.piCongrLeft_apply_apply (fun j : ι × ℤˣ => List (a (ρ j.1)).solutions) η _ ⟨r, e⟩

/-- The sign of a net with given words. -/
theorem netSign_mk {y : ∀ r, (p r).solutions} {w : ∀ j : ι × ℤˣ, List (a (ρ j.1)).solutions}
    (h : ∀ r, (p r).IsCut (endPlace ρ η r) a k₀ (y r) fun e => w (η ⟨r, e⟩)) :
    netSign ρ η p S (fun r => ⟨(y r, fun e => w (η ⟨r, e⟩)), h r⟩) =
      S y fun i => w (i, 1) ++ w (i, -1) := by
  have h1 : netWords ρ η p (fun r => ⟨(y r, fun e => w (η ⟨r, e⟩)), h r⟩) = w := by
    funext j
    obtain ⟨⟨r, e⟩, rfl⟩ := η.surjective j
    exact netWords_apply r e
  rw [netSign, h1]

variable [Fintype ϑ] [Fintype ι] [Fintype R] [∀ r, Fintype (E r)]

open scoped Classical in
/-- The sign of a net with other contents of the half `r`. -/
theorem HasWordSigns.hasNetSign_update
    (hS : HasWordSigns η p (fun i => a (ρ i)) (fun i => t (ρ i)) (fun i => τ (ρ i)) s U S)
    (hρ : Injective ρ) (r : R) (z : (p r).Content (endPlace ρ η r) a k₀) :
    (netSign ρ η p S (update x r z) = 1 ∨ netSign ρ η p S (update x r z) = -1) ∧
    HasNetSign U (((p r).block (endPlace ρ η r) a t τ s z.1.1 z.1.2).left (endPlace ρ η r) +
      ∑ r' ∈ {r}ᶜ, ((p r').block (endPlace ρ η r') a t τ s (x r').1.1 (x r').1.2).left
        (endPlace ρ η r'))
      (((p r).block (endPlace ρ η r) a t τ s z.1.1 z.1.2).right (endPlace ρ η r) +
        (∑ r' ∈ {r}ᶜ, ((p r').block (endPlace ρ η r') a t τ s (x r').1.1 (x r').1.2).right
          (endPlace ρ η r') + ∑ i, inNeck (ρ i) 0 [(t (ρ i)).marked s (τ (ρ i) k₀)]))
      (netSign ρ η p S (update x r z)) := by
  obtain ⟨h1, h2⟩ := hS.hasNetSign hρ (k₀ := k₀) (y := fun r' => (update x r z r').1.1)
    (w := netWords ρ η p (update x r z)) fun r' => by
      simp only [netWords_apply]
      exact (update x r z r').2
  refine ⟨h1, ?_⟩
  simp only [netWords_apply] at h2
  rw [Fintype.sum_eq_add_sum_compl r, Fintype.sum_eq_add_sum_compl r, update_self, add_assoc] at h2
  have h3 {β : Type 1} [AddCommMonoid β] (F : ∀ r', (p r').Content (endPlace ρ η r') a k₀ → β) :
      ∑ r' ∈ {r}ᶜ, F r' (update x r z r') = ∑ r' ∈ {r}ᶜ, F r' (x r') :=
    Finset.sum_congr rfl fun r' hr => by
      rw [update_of_ne (Finset.notMem_singleton.1 (Finset.mem_compl.1 hr))]
  rw [← h3 fun r' v => ((p r').block (endPlace ρ η r') a t τ s v.1.1 v.1.2).left
    (endPlace ρ η r'), ← h3 fun r' v => ((p r').block (endPlace ρ η r') a t τ s v.1.1
      v.1.2).right (endPlace ρ η r')]
  exact h2

end Content

section Slot

variable {ϑ K I : Type} [Fintype ϑ] {N : I → Type} [∀ i, TopologicalSpace (N i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N i)] [∀ i, IsManifold (𝓡 3) ∞ (N i)]
  [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)] [∀ i, MulAction (Fin 2 → ℤˣ) (N i)]
  {f : ∀ k : I × ℤˣ, Fin 3 → (y : N k.1) → TangentSpace (𝓡 3) y}
  {hf : ∀ k, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f k) univ}
  {hf' : ∀ k, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -f k i y) univ}
  {B : ∀ k : I × ℤˣ, N k.1 → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ k : I × ℤˣ, N k.1 → ℍ[ℝ]}
  {T : ∀ k, SliceTerm (hf k) pairTwist} {V : ∀ k : I × ℤˣ, Set (N k.1)}
  {a t : ∀ i, NetPiece ϑ (N i) ℤˣ K} {τ : ∀ i, K ≃ (t i).solutions} {s : ℝ≥0} {k₀ : K}
  {U : Ultrafilter ℝ}

variable (f hf' B b T V t τ s U) in
/-- The half `p` with words up to the base points is a block of closed nets, and `σ` are the signs
of these nets. -/
structure IsSlot {E : Type} [Fintype E] (κ : E → I × ℤˣ) (p : MixedPiece ϑ (fun e => N (κ e).1) K)
    (σ : p.Content κ a k₀ → ℤ) : Prop where
  eq_one_or (z : p.Content κ a k₀) : σ z = 1 ∨ σ z = -1
  exists_isContext : ∃ m n, IsContext f hf' B b T V κ m n ∧ ∀ z : p.Content κ a k₀,
    HasNetSign U ((p.block κ a t τ s z.1.1 z.1.2).left κ + m)
      ((p.block κ a t τ s z.1.1 z.1.2).right κ + n) (σ z)

section Net

variable {ι R : Type} [Fintype ι] [Fintype R] [DecidableEq R] {E : R → Type} [∀ r, Fintype (E r)]
  {ρ : ι → I} {η : (Σ r, E r) ≃ ι × ℤˣ}
  {p : ∀ r, MixedPiece ϑ (fun e : E r => N (ρ (η ⟨r, e⟩).1)) K}
  {S : (∀ r, (p r).solutions) → (∀ i, List (a (ρ i)).solutions) → ℤ}

/-- **The blocks of a net.** -/
theorem HasWordSigns.isSlot
    (hS : HasWordSigns η p (fun i => a (ρ i)) (fun i => t (ρ i)) (fun i => τ (ρ i)) s U S)
    (hρ : Injective ρ) (ht : ∀ i k, (MarkedHalf.map (N' := fun k : I × ℤˣ => N k.1)
      (fun σ => (i, σ)) ((t i).marked s (τ i k))).IsAt (fun k y => -B k y) b
        (fun k => (T k).reverse (hf' k)) V)
    (hp : ∀ r x u, ((p r).block (endPlace ρ η r) a t τ s x u).IsAt (κ := endPlace ρ η r) f hf' B b T
      V) (x : ∀ r, (p r).Content (endPlace ρ η r) a k₀) (r : R) :
    IsSlot f hf' B b T V t τ s U (endPlace ρ η r) (p r)
      fun z => netSign ρ η p S (update x r z) := by
  obtain rfl : ‹DecidableEq R› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h1 := WordBlock.isContext (f := f) (hf' := hf') (B := B) (b := b) (T := T) (V := V) hρ
    (X := fun r => (p r).block (endPlace ρ η r) a t τ s (x r).1.1 (x r).1.2)
    (Q := fun i => (t (ρ i)).marked s (τ (ρ i) k₀))
    (fun r => (p r).isLabelled_block (endPlace ρ η r) a t τ s _ _) (fun r => hp r _ _)
    (fun i => Multiset.map_id _) (fun i => ht _ _) r
  exact ⟨fun z => (hS.hasNetSign_update hρ r z).1, _, _, h1,
    fun z => (hS.hasNetSign_update hρ r z).2⟩

end Net

variable [∀ i, T2Space (N i)] [∀ i, CompactSpace (N i)] [∀ i, Nonempty (N i)]
  {ht : ∀ k, IsTwist (f k) pairTwist} {E : Type} [Fintype E] {κ : E → I × ℤˣ}
  {p : MixedPiece ϑ (fun e => N (κ e).1) K}

/-- **The signs of a half with words** do not depend on the net, up to a constant. -/
theorem exists_forall_isSlot (hT : ∀ k, (T k).IsLoopSum (ht k) (V k))
    (hp : ∀ x u, (p.block κ a t τ s x u).IsAt (κ := κ) f hf' B b T V)
    (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ g : p.Content κ a k₀ → ℤˣ,
      (∀ z z', (∀ σ, IsSlot f hf' B b T V t τ s U κ p σ → σ z = σ z') → g z = g z') ∧
      ∀ σ, IsSlot f hf' B b T V t τ s U κ p σ → ∃ ε : ℤˣ, ∀ z, σ z = (g z * ε : ℤˣ) := by
  choose m n hmn hs using fun
    σ : {σ : p.Content κ a k₀ → ℤ // IsSlot f hf' B b T V t τ s U κ p σ} => σ.2.exists_isContext
  obtain ⟨g, ε, h1, h2⟩ := exists_eq_mul_of_exchange (s := fun (z : p.Content κ a k₀)
    (σ : {σ : p.Content κ a k₀ → ℤ // IsSlot f hf' B b T V t τ s U κ p σ}) => σ.1 z)
    (fun z σ => σ.2.eq_one_or z) (WordBlock.exchange hT (fun z => p.isLabelled_block κ a t τ s _ _)
      (fun z => hp _ _) hmn hU fun z σ => hs σ z)
  exact ⟨g, fun z z' h => h1 z z' fun σ => h σ.1 σ.2,
    fun σ hσ => ⟨ε ⟨σ, hσ⟩, fun z => h2 z ⟨σ, hσ⟩⟩⟩

end Slot

end FurtherProofs.PropertyP
