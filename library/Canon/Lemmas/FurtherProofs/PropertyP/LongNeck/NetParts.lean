/-
Nets in which a half is replaced by its parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSteps

/-!
# Parts of halves in nets

If one of the halves of a net is a disjoint union of further halves, then these are halves of the
net, too.

## Main results

* `FurtherProofs.PropertyP.SolvedHalf.IsNet.of_isSum`
* `FurtherProofs.PropertyP.HasNetSign.of_isSum`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- A half is the disjoint union of itself. -/
theorem SolvedHalf.isSum_self (M : SolvedHalf ϑ f A c) :
    M.IsSum (fun _ : Unit => M) (fun _ => id) (fun _ => id) (Equiv.uniqueSigma _) := by
  refine ⟨⟨fun _ => ⟨(Diffeomorph.refl J N ∞).isLocalDiffeomorph, injective_id, fun _ _ => rfl,
    fun i y => congrArg (fun B => B (f i y)) (mfderiv_id (M := N))⟩, fun _ => ⟨injective_id,
    contMDiff_id, fun _ _ => rfl, fun i x =>
      congrArg (fun B => B (M.toPiece.frame i x)) (mfderiv_id (M := M.toPiece))⟩,
    (Equiv.uniqueSigma fun _ : Unit => M.toPiece).bijective, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl⟩, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ => rfl, by simp [iUnion_const], by simp, by simp⟩, ⟨fun _ => ⟨fun i s => ⟨rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ => (image_id _).symm, fun _ => (image_id _).symm⟩, fun _ _ _ => (image_id _).symm,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ z hz => (hz ⟨z, rfl⟩).elim, fun _ _ _ _ _ z hz => (hz ⟨z, rfl⟩).elim⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable {Λ N₀ : Type} {L : SolvedHalf ϑ f A c} {p : LabelledHalf ϑ N₀ Λ J}
  {m : Multiset (LabelledHalf ϑ N₀ Λ J)} {i : Λ → N₀ → N}

/-- **A part of a net** which is a disjoint union is replaced by its parts. -/
theorem SolvedHalf.IsNet.of_isSum (h : L.IsNet (p ::ₘ m) i) {β : Type} [Fintype β]
    {q : β → LabelledHalf ϑ N₀ Λ J} {φ : ∀ b, (q b).slices → p.slices}
    {j : ∀ b, (q b).half.toPiece → p.half.toPiece} {g : _}
    (hp : p.half.IsSum (fun b => (q b).half) φ j g)
    (hq : ∀ b x, ∃ x', p.label x' = (q b).label x ∧ ∀ y, φ b ((q b).copy x y) = p.copy x' y) :
    L.IsNet (Finset.univ.val.map q + m) i := by
  obtain ⟨α, _, p₀, rfl⟩ : ∃ (α : Type) (_ : Fintype α) (p₀ : α → LabelledHalf ϑ N₀ Λ J),
      Finset.univ.val.map p₀ = m := ⟨Fin m.toList.length, _, m.toList.get, by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  have h1 : ∀ {X : Type} [Fintype X] (u : X → LabelledHalf ϑ N₀ Λ J),
      Finset.univ.val.map u = ∑ x, {u x} := fun u => by
    rw [← Multiset.sum_map_singleton (Finset.univ.val.map u), Multiset.map_map]
    rfl
  let P : Option α → LabelledHalf ϑ N₀ Λ J := fun | none => p | some a => p₀ a
  have h2 : p ::ₘ Finset.univ.val.map p₀ = Finset.univ.val.map P := by
    rw [h1, h1, Fintype.sum_option, Multiset.singleton_add]
  rw [h2] at h
  obtain ⟨ψ, l, k, h, hi⟩ := h.exists_isSum
  let Q : β ⊕ α → LabelledHalf ϑ N₀ Λ J := Sum.elim q p₀
  let γ : Option α → Type := fun | none => β | some _ => Unit
  let _ : ∀ o, Fintype (γ o) := fun
    | none => inferInstanceAs (Fintype β)
    | some _ => inferInstanceAs (Fintype Unit)
  let θ : ∀ o, γ o → β ⊕ α := fun | none => .inl | some a => fun _ => .inr a
  let ψ' : ∀ s, (Q s).slices → N := fun
    | .inl b => fun y => ψ none (φ b y)
    | .inr a => fun y => ψ (some a) y
  let l' : ∀ s, (Q s).half.toPiece → L.toPiece := fun
    | .inl b => fun y => l none (j b y)
    | .inr a => fun y => l (some a) y
  let φ' : ∀ o c, (Q (θ o c)).slices → (P o).slices := fun
    | none => φ
    | some a => fun _ => id
  let j' : ∀ o c, (Q (θ o c)).half.toPiece → (P o).half.toPiece := fun
    | none => j
    | some a => fun _ => id
  let g' : ∀ o, (Σ c, Fin (Q (θ o c)).half.places.length) ≃ Fin (P o).half.places.length := fun
    | none => g
    | some a => Equiv.uniqueSigma _
  have h3 : Bijective fun p : Σ o, γ o => θ p.1 p.2 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | a, b⟩ ⟨_ | a', b'⟩ hab
      · exact congrArg (Sigma.mk none) (Sum.inl_injective hab)
      · exact (Sum.inl_ne_inr hab).elim
      · exact (Sum.inr_ne_inl hab).elim
      · obtain rfl : a = a' := Sum.inr_injective hab
        rfl
    · rintro (b | a)
      · exact ⟨⟨none, b⟩, rfl⟩
      · exact ⟨⟨some a, ()⟩, rfl⟩
  have h4 : ∀ o, (P o).half.IsSum (fun c => (Q (θ o c)).half) (φ' o) (j' o) (g' o)
    | none => hp
    | some a => (p₀ a).half.isSum_self
  obtain ⟨k', h5⟩ := SolvedHalf.IsSum.exists_of_group (P := fun s => (Q s).half) h3 (φ := ψ')
    (j := l') h h4 (fun | none | some _ => fun _ _ => rfl) fun | none | some _ => fun _ _ => rfl
  refine ⟨β ⊕ α, _, Q, ψ', l', k', ?_, h5, ?_⟩
  · rw [h1, h1, h1, Fintype.sum_sum_type]
    rfl
  · rintro (b | a) x y
    · obtain ⟨x', hx, hy⟩ := hq b x
      exact (congrArg (ψ none) (hy y)).trans ((hi none x' y).trans (congrArg (fun l => i l y) hx))
    · exact hi (some a) x y

variable [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {U : Ultrafilter ℝ}

/-- A part of a net is replaced by its parts. -/
theorem HasNetSign.of_isSum {O : LabelledHalf ϑ N₀ Λ J} {m n : Multiset (LabelledHalf ϑ N₀ Λ J)}
    {s : ℤ} (h : HasNetSign U (O ::ₘ m) n s) {β : Type} [Fintype β] {q : β → LabelledHalf ϑ N₀ Λ J}
    {φ : ∀ b, (q b).slices → O.slices} {j : ∀ b, (q b).half.toPiece → O.half.toPiece} {g : _}
    (hO : O.half.IsSum (fun b => (q b).half) φ j g)
    (hq : ∀ b x, ∃ x', O.label x' = (q b).label x ∧ ∀ y, φ b ((q b).copy x y) = O.copy x' y) :
    HasNetSign U (Finset.univ.val.map q + m) n s := by
  obtain ⟨K, _, _, _, _, _, _, _, F, A, c, L, R, i, hL, hR, h⟩ := h
  exact ⟨K, _, _, _, ‹_›, _, ‹_›, ‹_›, F, A, c, L, R, i, hL.of_isSum hO hq, hR, h⟩

end FurtherProofs.PropertyP
