import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Copies

/-!
# Infinitely many copies of a bundle absorb its subbundles

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.subSplitting`: infinitely many copies of a bundle are a subbundle
  and infinitely many copies.
* `FurtherNotions.Copies.band`: operators with a hopping between neighbouring copies.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

open HilbertSum

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle

variable {L D : TwistedHilbertBundle τ} {η : C(τ.space, L.fiber →L[ℂ] D.fiber)}

variable (η) in
/-- Copies of the orthogonal complement of a subbundle, with the subbundle taken from the next
copy. -/
def next : C(τ.space, D.copies.fiber →L[ℂ] D.copies.fiber) :=
  ⟨fun x => Copies.mapC (1 - η x ∘L adj η x) +
      Copies.mapC (η x ∘L adj η x) ∘L Copies.pull Nat.succ Nat.succ_injective, by
    have h := η.continuous.clm_comp (adj η).continuous
    exact (Copies.continuous_mapC.comp (continuous_const.sub h)).add
      ((Copies.continuous_mapC.comp h).clm_comp continuous_const)⟩

lemma next_apply (x : τ.space) (f : Copies ℕ D.fiber) (i : ℕ) :
    Copies.eval i (next η x f) =
      f i - η x (adj η x (f i)) + η x (adj η x (f (i + 1))) := rfl

/-- **Infinitely many copies of a bundle are a subbundle and infinitely many copies.** -/
def subSplitting (hη : L.IsEven D η) (h : ∀ x v, ‖η x v‖ = ‖v‖) :
    D.copies.Splitting L D.copies where
  fst := ⟨fun x => adj η x ∘L Copies.eval 0, (adj η).continuous.clm_comp continuous_const⟩
  snd := next η
  norm_sq x := fun f : Copies ℕ D.fiber => by
    have h₀ (v) : adj η x (η x v) = v :=
      DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (h x)) v
    let a := Copies.mapC (1 - η x ∘L adj η x) f
    let b := Copies.mapC (η x ∘L adj η x) f
    let c := Copies.pull Nat.succ Nat.succ_injective b
    have h₁ (v w : D.fiber) : ⟪v - η x (adj η x v), η x (adj η x w)⟫_ℂ = 0 := by
      rw [← adj_inner_left, map_sub, h₀, sub_self, inner_zero_left]
    have h₂ {u v : Copies ℕ D.fiber} (h : ∀ i, ⟪u i, v i⟫_ℂ = 0) :
        ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), (Copies.hasSum_inner u v).unique (hasSum_zero.congr_fun h)]
      simp
    have h₃ : a + b = f := Copies.ext fun i => sub_add_cancel _ _
    have h₄ : ‖b 0‖ ^ 2 + ‖c‖ ^ 2 = ‖b‖ ^ 2 := Copies.norm_sq_add_norm_pull_sq Nat.succ_injective
      Nat.succ_ne_zero (fun _ h => Nat.exists_eq_succ_of_ne_zero h |>.imp fun _ => Eq.symm) b
    have h₅ : ‖adj η x (f 0)‖ = ‖b 0‖ := (h x _).symm
    show ‖adj η x (f 0)‖ ^ 2 + ‖a + c‖ ^ 2 = ‖f‖ ^ 2
    rw [h₅, h₂ fun i => h₁ (f i) (f (i + 1)), add_left_comm, h₄, ← h₃, h₂ fun i => h₁ (f i) (f i)]
  surjective x v := fun g : Copies ℕ D.fiber => by
    have h₀ (v) : adj η x (η x v) = v :=
      DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (h x)) v
    let p := η x ∘L adj η x
    obtain ⟨f, h₁, h₂⟩ := Copies.exists_eq_of_pull Nat.succ_injective Nat.succ_ne_zero
      (η x v + (g 0 - η x (adj η x (g 0)))) (Copies.mapC p g +
        Copies.mapC (1 - p) (Copies.pull Nat.succ Nat.succ_injective g))
    have h₃ (i : ℕ) : f (i + 1) = η x (adj η x (g i)) + (g (i + 1) - η x (adj η x (g (i + 1)))) :=
      DFunLike.congr_fun h₂ i
    refine ⟨f, ?_, Copies.ext fun i => (next_apply x f i).trans ?_⟩
    · show adj η x (f 0) = v
      rw [h₁]
      simp [h₀]
    · cases i with
      | zero => simp [h₀, h₁, h₃]
      | succ i => simp [h₀, h₃]
  fst_op e x := fun f : Copies ℕ D.fiber => hη.adj.map_op e x (f 0)
  snd_op e x := fun f : Copies ℕ D.fiber => Copies.ext fun i => by
    have h₁ (v) := hη.adj.map_op e x v
    have h₂ (v) := hη.map_op e x v
    refine (next_apply _ _ i).trans ((?_ : _ = D.op e x _).trans
      (congrArg (D.op e x) (next_apply x f i).symm))
    rw [map_add, map_sub, ← h₂, ← h₂, ← h₁, ← h₁]
    rfl
  fst_grading x := fun f : Copies ℕ D.fiber => hη.adj.map_grading x (f 0)
  snd_grading x := fun f : Copies ℕ D.fiber => Copies.ext fun i => by
    have h₁ (v) := hη.adj.map_grading x v
    have h₂ (v) := hη.map_grading x v
    refine (next_apply _ _ i).trans ((?_ : _ = D.grading x _).trans
      (congrArg (D.grading x) (next_apply x f i).symm))
    rw [map_add, map_sub, ← h₂, ← h₂, ← h₁, ← h₁]
    rfl

end TwistedHilbertBundle

namespace Copies

variable {V X : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The operator on infinitely many copies with one operator at every site, a hopping between
neighbours, and another operator at the first site. -/
def band (A B C : V →L[ℂ] V) : Copies ℕ V →L[ℂ] Copies ℕ V :=
  mapC A + mapC B ∘L pull Nat.succ Nat.succ_injective +
    push Nat.succ_injective ∘L mapC B.adjoint + single 0 ∘L C ∘L eval 0

lemma continuous_band {A B C : X → V →L[ℂ] V} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) : Continuous fun x => band (A x) (B x) (C x) :=
  (((continuous_mapC.comp hA).add ((continuous_mapC.comp hB).clm_comp continuous_const)).add
    (continuous_const.clm_comp (continuous_mapC.comp
      ((ContinuousLinearMap.adjoint (𝕜 := ℂ)).continuous.comp hB)))).add
    (continuous_const.clm_comp (hC.clm_comp continuous_const))

variable (A B C : V →L[ℂ] V) (f : Copies ℕ V)

lemma band_zero : band A B C f 0 = A (f 0) + B (f 1) + C (f 0) := by
  show A (f 0) + B (f 1) + push Nat.succ_injective (mapC B.adjoint f) 0 +
    single 0 (C (f 0)) 0 = _
  rw [push_of_ne _ _ fun i => (Nat.succ_ne_zero i).symm, single_apply, if_pos rfl, add_zero]

lemma band_succ (i : ℕ) :
    band A B C f (i + 1) = A (f (i + 1)) + B (f (i + 2)) + B.adjoint (f i) := by
  show A (f (i + 1)) + B (f (i + 2)) + push Nat.succ_injective (mapC B.adjoint f) (i + 1) +
    single 0 (C (f 0)) (i + 1) = _
  rw [show push Nat.succ_injective (mapC B.adjoint f) (i + 1) = _ from push_apply _ _ i,
    single_apply, if_neg (Nat.succ_ne_zero i), add_zero]
  rfl

end Copies

end FurtherNotions
