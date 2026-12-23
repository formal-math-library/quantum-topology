/-
The signs of the double of a half, as products.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.DoubleNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetSlots
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.OneSignNet

/-!
# The signs of a double

Two copies of a half `P` and middle parts `M l` between their ends form a closed net, and so do
every middle part and another half with two ends.  If the words in the necks pass a base point, then
the signs of these nets are products of signs of the halves with the words next to them.

## Main result

* `FurtherProofs.PropertyP.exists_isBlockSign`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

open MarkedHalf WordBlock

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
  {U : Ultrafilter ℝ} {E : Type} [Fintype E] {κ : E → I × ℤˣ}
  {p : MixedPiece ϑ (fun e => N (κ e).1) K}
  {S : SliceTerm p.isFrame pairTwist} {W : Set p.slices}

/-- **The signs of a half with one sign** which is a block of closed nets without words. -/
theorem IsSlot.eq_of_hasOneSign {σ : p.Content κ a k₀ → ℤ}
    (hσ : IsSlot f hf' B b T V t τ s U κ p σ) (hp : p.HasOneSign fun _ => k₀)
    (hS : ∀ v, (p.solved s v).IsRegular S W) (hU : (U : Filter ℝ) ≤ atTop)
    {z z' : p.Content κ a k₀} (hz : z.1.2 = fun _ => []) (hz' : z'.1.2 = fun _ => []) :
    σ z = σ z' := by
  obtain ⟨m, n, hmn, hs⟩ := hσ.exists_isContext
  let P (e : E) : ℤ := if (κ e).2 = 1 then 0 else 1
  have h1 (z : p.Content κ a k₀) (hz : z.1.2 = fun _ => []) : p.point z.1.1 = (fun _ => k₀) ∧
      HasNetSign U (atEnds (fun e => (κ e).1) P (p.marked s z.1.1) ::ₘ m) n (σ z) := by
    obtain ⟨⟨x, u⟩, hu⟩ := z
    obtain rfl := hz
    refine ⟨funext fun e => ?_,
      by simpa [left, right, MixedPiece.block, inNeck] using hs ⟨(x, _), hu⟩⟩
    have h1 := hu e
    split_ifs at h1
    exacts [h1, h1.symm]
  refine Int.eq_of_mul_eq_one (hp.netSign_eq (κ := fun e => ((κ e).1, P e)) hS (fun q hq => ?_)
    (fun q hq => (hmn.right q hq).1.bijective.2) (h1 z hz).1 (h1 z' hz').1 ?_ hU (h1 z hz).2
    (h1 z' hz').2)
  · obtain ⟨i₁, i₂, i₃, hq, S, W, h, -⟩ := (hmn.left q hq).1.exists_isRegular
    exact ⟨i₁, i₂, i₃, hq, S, W, h⟩
  · refine Multiset.subset_of_le (Eq.le ?_)
    rw [← hmn.labels_add_eq, labels_cons, add_comm, ← Multiset.sum_map_singleton
      (Finset.univ.val.map _), Multiset.map_map]
    rfl

end Slot

variable {ϑ K L : Type} [Fintype ϑ] [Fintype L] {N : L → Type} [∀ l, TopologicalSpace (N l)]
  [∀ l, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N l)] [∀ l, IsManifold (𝓡 3) ∞ (N l)]
  [∀ l, MeasurableSpace (N l)] [∀ l, BorelSpace (N l)] [∀ l, MulAction (Fin 2 → ℤˣ) (N l)]
  [∀ l, CompactSpace (N l)] [∀ l, T2Space (N l)] [∀ l, Nonempty (N l)]
  {f : ∀ l, Fin 3 → (y : N l) → TangentSpace (𝓡 3) y}
  {hf : ∀ l, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f l) univ}
  {ht : ∀ l, IsTwist (f l) pairTwist} {T : ∀ l, NeckTerm (hf l) K} {V : ∀ l, Set (N l)}
  {A : ∀ l, N l → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ l, N l → ℍ[ℝ]} {P : MixedPiece ϑ N K}
  {M M' : ∀ l, MixedPiece ϑ (fun _ : Bool => N l) K} {a t : ∀ l, NetPiece ϑ (N l) ℤˣ K}
  {τ : ∀ l, K ≃ (t l).solutions} {s : ℝ≥0} {k₀ : K} {u : ℝ} {u₁ u₂ u₃ u₄ : L → ℝ}
  {U : Ultrafilter ℝ}
  {S : (∀ r, (doublePiece P M r).solutions) → (∀ i : L × Bool, List (a i.1).solutions) → ℤ}
  {S' : ∀ l, (∀ b : Bool, (cond b (M l) (M' l)).solutions) →
    (Bool → List (a l).solutions) → ℤ}

/-- **The signs of the double** and of the middle parts which are closed up are products, if all
words are cut at the critical point `k₀`. -/
theorem exists_isBlockSign (hT : ∀ l, (T l).term.IsLoopSum (ht l) (V l))
    (hP : P.IsRegular s 1 T V u) (hPe : P.HasEnds f 1 A c) (hP₁ : P.HasOneSign fun _ => k₀)
    (hM : ∀ l, (M l).IsRegular s (-1) (fun _ => T l) (fun _ => V l) (u₁ l))
    (hMe : ∀ l, (M l).HasEnds (fun _ => f l) (-1) (fun _ => A l) fun _ => c l)
    (hM' : ∀ l, (M' l).IsRegular s 1 (fun _ => T l) (fun _ => V l) (u₂ l))
    (hMe' : ∀ l, (M' l).HasEnds (fun _ => f l) 1 (fun _ => A l) fun _ => c l)
    (ha : ∀ l, (a l).IsRegular s (fun e => -e) (fun _ => T l) (V l) (u₃ l))
    (hae : ∀ l, (a l).HasEnds (f l) (fun e => -e) (fun _ => A l) fun _ => c l)
    (hq : ∀ l, (t l).IsRegular s (fun e => -e) (fun _ => T l) (V l) (u₄ l))
    (hqe : ∀ l, (t l).HasEnds (f l) (fun e => -e) (fun _ => A l) fun _ => c l)
    (hU : (U : Filter ℝ) ≤ atTop)
    (hS : HasWordSigns (doubleJoint L) (doublePiece P M) (fun i => a i.1) (fun i => t i.1)
      (fun i => τ i.1) s U S)
    (hS' : ∀ l, HasWordSigns (N := fun _ => N l) pairJoint (fun b => cond b (M l) (M' l))
      (fun _ => a l) (fun _ => t l) (fun _ => τ l) s U (S' l)) :
    ∃ κ κ' g h h', IsBlockSign S S' k₀ κ κ' g h h' := by
  obtain ⟨hf', hf₁, ht', T', hT', h1, h2⟩ := MixedPiece.exists_forall_isAt_block (I := L × Bool)
    (N := fun i => N i.1) (T := fun i => T i.1) (V := fun i => V i.1) (A := fun i => A i.1)
    (c := fun i => c i.1) (a := fun i => a i.1) (t := fun i => t i.1) (fun i => hT i.1)
    (fun i => ha i.1) (fun i => hae i.1) (fun i => hq i.1) (fun i => hqe i.1) fun i => τ i.1
  -- the signs of the blocks
  let a' (i : L × Bool) := a i.1
  let κP (l : L) : (L × Bool) × ℤˣ := ((l, false), 1)
  let κM (l : L) (b : Bool) : (L × Bool) × ℤˣ := ((l, b), -1)
  let κM' (l : L) (b : Bool) : (L × Bool) × ℤˣ := ((l, b), 1)
  have hP₂ := h2 (κ := κP) (p := P) hP hPe
  have hM₂ (l : L) := h2 (κ := κM l) (p := M l) (hM l) (hMe l)
  have hM₂' (l : L) := h2 (κ := κM' l) (p := M' l) (hM' l) (hMe' l)
  obtain ⟨g, hg, hg'⟩ := exists_forall_isSlot (κ := κP) (p := P) (a := a') (t := fun i => t i.1)
    (τ := fun i => τ i.1) (k₀ := k₀) hT' hP₂ hU
  choose h hh hh' using fun l => exists_forall_isSlot (κ := κM l) (p := M l) (a := a')
    (t := fun i => t i.1) (τ := fun i => τ i.1) (k₀ := k₀) hT' (hM₂ l) hU
  choose h' hh₁ hh₁' using fun l => exists_forall_isSlot (κ := κM' l) (p := M' l) (a := a')
    (t := fun i => t i.1) (τ := fun i => τ i.1) (k₀ := k₀) hT' (hM₂' l) hU
  -- the double
  let G : ∀ r, (doublePiece P M r).Content (endPlace id (doubleJoint L) r) a' k₀ → ℤˣ
    | .inl false => g
    | .inl true => g
    | .inr l => h l
  classical
  have hD (b : Bool) := HasWordSigns.isSlot (I := L × Bool) (N := fun i => N i.1) (ι := L × Bool)
    (η := doubleJoint L) (ρ := fun i => (i.1, cond b (!i.2) i.2)) (p := doublePiece P M) (a := a')
    (t := fun i => t i.1) (τ := fun i => τ i.1) (k₀ := k₀) hS (by
      rintro ⟨i, e⟩ ⟨j, e'⟩ h
      cases b <;> simpa using h) h1 (by
      rintro (b | l)
      · exact h2 (κ := fun l => ((l, _), 1)) (p := P) hP hPe
      · exact h2 (κ := fun e => ((l, _), -1)) (p := M l) (hM l) (hMe l))
  have h3 (r) (x : ∀ r, (doublePiece P M r).Content (endPlace id (doubleJoint L) r) a' k₀) :
      ∃ ε : ℤˣ, ∀ z, netSign (N := fun i => N i.1) (a := a') id (doubleJoint L) (doublePiece P M) S
        (update x r z) = (G r z * ε : ℤˣ) := by
    rcases r with (_ | _) | l
    · exact hg' _ (hD false x (.inl false))
    · exact hg' _ (hD true x (.inl true))
    · exact hh' l _ (hD false x (.inr l))
  obtain ⟨κ, hκ⟩ := exists_eq_mul_prod h3
  -- the middle parts which are closed up
  let G' (l : L) : ∀ r : Bool, MixedPiece.Content (N := fun i : L × Bool => N i.1)
      (endPlace (fun b => (l, b)) pairJoint r) (cond r (M l) (M' l)) a' k₀ → ℤˣ
    | false => h' l
    | true => h l
  have hR (l : L) := HasWordSigns.isSlot (I := L × Bool) (N := fun i => N i.1) (ι := Bool)
    (η := pairJoint) (ρ := fun b => (l, b)) (p := fun b => cond b (M l) (M' l)) (a := a')
    (t := fun i => t i.1) (τ := fun i => τ i.1) (k₀ := k₀) (hS' l) (Prod.mk_right_injective l) h1
    (by
      rintro (_ | _)
      · exact h2 (κ := κM' l) (p := M' l) (hM' l) (hMe' l)
      · exact h2 (κ := κM l) (p := M l) (hM l) (hMe l))
  have h4 (l) (r : Bool) (x : ∀ r : Bool, MixedPiece.Content (N := fun i : L × Bool => N i.1)
      (endPlace (fun b => (l, b)) pairJoint r) (cond r (M l) (M' l)) a' k₀) :
      ∃ ε : ℤˣ, ∀ z, netSign (N := fun i : L × Bool => N i.1) (a := a') (fun b => (l, b)) pairJoint
        (fun b => cond b (M l) (M' l)) (S' l) (update x r z) = (G' l r z * ε : ℤˣ) := by
    cases r
    · exact hh₁' l _ (hR l x false)
    · exact hh' l _ (hR l x true)
  choose κ' hκ' using fun l => exists_eq_mul_prod (h4 l)
  refine ⟨κ, κ', fun x w => extend Subtype.val g 1 (x, w),
    fun l x w => extend Subtype.val (h l) 1 (x, w), fun l x w => extend Subtype.val (h' l) 1 (x, w),
    fun x x' hx hx' => ?_, fun y w hw => ?_, fun l y w hw => ?_⟩
  · obtain ⟨Q, X, -, -, -, hF⟩ := hP
    have h5 (z : P.Content κP a' k₀) := Subtype.val_injective.extend_apply g 1 z
    refine (h5 ⟨(x, fun _ => []), congrFun hx⟩).trans
      (.trans ?_ (h5 ⟨(x', fun _ => []), congrFun hx'⟩).symm)
    exact hg _ _ fun σ hσ => hσ.eq_of_hasOneSign hP₁ (fun v => hF.isRegular v) hU rfl rfl
  · have h5 := hκ fun r => ⟨(y r, fun e => w (doubleJoint L ⟨r, e⟩)), hw r⟩
    rw [netSign_mk (N := fun i : L × Bool => N i.1) (a := a') (ρ := id) hw, Fintype.prod_sum_type,
      Fintype.prod_bool, mul_comm (G (.inl true) _)] at h5
    refine h5.trans (congrArg (fun z : ℤˣ => ((κ * z : ℤˣ) : ℤ)) (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) ?_ ?_) (Finset.prod_congr rfl fun l _ => ?_)))
    · exact (Subtype.val_injective.extend_apply g 1
        ⟨(_, fun l => w ((l, false), 1)), hw (.inl false)⟩).symm
    · exact (Subtype.val_injective.extend_apply g 1
        ⟨(_, fun l => w ((l, true), 1)), hw (.inl true)⟩).symm
    · exact (Subtype.val_injective.extend_apply (h l) 1
        ⟨(_, fun b => w ((l, b), -1)), hw (.inr l)⟩).symm
  · have h5 (r : Bool) : MixedPiece.IsCut (N := fun i : L × Bool => N i.1)
        (endPlace (fun b => (l, b)) pairJoint r) (cond r (M l) (M' l)) a' k₀ (y r)
          fun e => w (pairJoint ⟨r, e⟩) := by
      cases r
      exacts [hw false, hw true]
    have h6 := hκ' l fun r => ⟨(y r, fun e => w (pairJoint ⟨r, e⟩)), h5 r⟩
    rw [netSign_mk (N := fun i : L × Bool => N i.1) (a := a') (ρ := fun b => (l, b)) h5,
      Fintype.prod_bool, mul_comm (G' l true _)] at h6
    refine h6.trans (congrArg (fun z : ℤˣ => ((κ' l * z : ℤˣ) : ℤ)) (congrArg₂ (· * ·) ?_ ?_))
    · exact (Subtype.val_injective.extend_apply (h' l) 1
        ⟨(_, fun b => w (b, 1)), hw false⟩).symm
    · exact (Subtype.val_injective.extend_apply (h l) 1
        ⟨(_, fun b => w (b, -1)), hw true⟩).symm

end FurtherProofs.PropertyP
