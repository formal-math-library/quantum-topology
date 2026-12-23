/-
Relative signs of borders and of operators between Banach spaces.
-/
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Framing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# The relative sign of two borders

Two borders that frame one linear map may have different numbers of vectors and functions.  Their
relative sign is that of operators between Banach spaces which read them.

## Main definitions

* `FurtherProofs.InstantonKnot.level S r`: the operator `S` with `r` further unknowns, which have
  to be zero.

## Main result

* `FurtherProofs.InstantonKnot.WeakSpaces.Reads.relSign_eq`
-/

open Set Filter Topology Module
open SingularInstanton (Border)
open SingularInstanton.Border (IsUniquelySolvable extend)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP
open ContinuousLinearMap (IsFredholm)

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator `S` with `r` further unknowns, which have to be zero. -/
def level {m n : ℕ} (S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)) (r : ℕ) :
    E × (Fin (m + r) → ℝ) →L[ℝ] F × (Fin (n + r) → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ F).prodCongr (append n r) :
      F × (Fin n → ℝ) × (Fin r → ℝ) →L[ℝ] F × (Fin (n + r) → ℝ))
    ∘L (ContinuousLinearEquiv.prodAssoc ℝ F (Fin n → ℝ) (Fin r → ℝ) : _ →L[ℝ] _)
    ∘L S.prodMap (.id ℝ (Fin r → ℝ))
    ∘L ((ContinuousLinearEquiv.prodAssoc ℝ E (Fin m → ℝ) (Fin r → ℝ)).symm : _ →L[ℝ] _)
    ∘L ((ContinuousLinearEquiv.refl ℝ E).prodCongr (append m r).symm :
      E × (Fin (m + r) → ℝ) →L[ℝ] E × (Fin m → ℝ) × (Fin r → ℝ))

theorem level_apply {m n : ℕ} (S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)) (r : ℕ) (x : E)
    (p : Fin (m + r) → ℝ) : level S r (x, p) =
      ((S (x, fun i => p (Fin.castAdd r i))).1, Fin.append (S (x, fun i => p (Fin.castAdd r i))).2
        fun i => p (Fin.natAdd m i)) := rfl

/-- The further unknowns do not change the operator with a sequence of unknowns. -/
theorem padded_level {m n : ℕ} (S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)) (r : ℕ) :
    padded (level S r) = padded S := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, t⟩ := x
  rw [padded_apply, padded_apply, level_apply]
  refine Prod.ext rfl (BoundedContinuousFunction.ext fun k => ?_)
  change Tail.cons (n + r) _ _ = Tail.cons n _ _
  rw [Tail.cons_apply, Tail.cons_apply]
  dsimp only
  rw [Tail.cons_symm_snd, Tail.cons_symm_snd]
  split_ifs with h1 h2 h2
  · exact Fin.append_left _ _ (⟨k, h2⟩ : Fin n)
  · refine (congrArg (Fin.append _ _) (Fin.ext (?_ : k = n + (k - n)))).trans
      ((Fin.append_right _ _ (⟨k - n, by omega⟩ : Fin r)).trans ?_)
    · omega
    · exact congrArg t (by simp [add_comm])
  · omega
  · congr 1
    omega

theorem isInvertible_level {m n : ℕ} {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}
    (hS : S.IsInvertible) (r : ℕ) : (level S r).IsInvertible :=
  .comp ⟨_, rfl⟩ (.comp ⟨_, rfl⟩ (.comp (hS.prodMap ⟨.refl ℝ (Fin r → ℝ), rfl⟩)
    (.comp ⟨_, rfl⟩ ⟨_, rfl⟩)))

namespace WeakSpaces

variable {U : Submodule ℝ X} {P : WeakSpaces U E F} {D : X → X} {L : E →L[ℝ] F}

open SingularInstanton.Border in
private theorem reads_level {b : Border X X} {S : E × (Fin b.m → ℝ) →L[ℝ] F × (Fin b.n → ℝ)}
    (hS : P.Reads L b.ψ b.Q b.M S) (r : ℕ) :
    P.Reads L (b.padψ (b.m + r)) (b.padQ (b.n + r)) (b.padM (b.m + r) (b.n + r)) (level S r) := by
  have hmem : ∀ j, b.padψ (b.m + r) j ∈ U := Fin.addCases
    (fun j => by rw [padψ_castAdd]; exact hS.mem j) fun j => by rw [padψ_natAdd]; exact U.zero_mem
  obtain ⟨A, hA, hAQ⟩ := hS.exists_lastMap
  refine ⟨⟨hmem, fun x p => ?_⟩, isInvertible_level hS.isInvertible r,
    (append b.n r : _ →L[ℝ] _) ∘L A.prodMap (.id ℝ (Fin r → ℝ))
      ∘L ((append b.n r).symm : _ →L[ℝ] _), ?_, fun x u y hx hy => ?_⟩
  · rw [level_apply, hS.fst_eq, Fin.sum_univ_add]
    have h1 : ∀ j : Fin r, p (Fin.natAdd b.m j) • P.value ⟨_, hmem (Fin.natAdd b.m j)⟩ = 0 :=
      fun j => by
        rw [show (⟨_, hmem (Fin.natAdd b.m j)⟩ : U) = 0 from Subtype.ext (padψ_natAdd ..),
          map_zero, smul_zero]
    rw [Finset.sum_eq_zero fun j _ => h1 j, add_zero]
    refine congrArg (L x + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (⟨_, hmem (Fin.castAdd r j)⟩ : U) = ⟨b.ψ j, hS.mem j⟩ from
      Subtype.ext (padψ_castAdd ..)]
  · have h1 := LinearMap.det_conj (A.toLinearMap.prodMap (LinearMap.id (R := ℝ) (M := Fin r → ℝ)))
      (append b.n r).toLinearEquiv
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h1
    exact hA.trans_eq h1.symm
  · have h1 := congrArg Prod.snd (extend_pad (fun _ => (0 : X)) b r (u : X) x.2)
    have h2 : S (x.1, fun j => x.2 (Fin.castAdd r j)) =
        (0, (S (x.1, fun j => x.2 (Fin.castAdd r j))).2) := by
      have h3 : (level S r x).1 = 0 := congrArg Prod.fst hy
      exact Prod.ext h3 rfl
    have h3 : (append b.n r).symm y = ((S (x.1, fun j => x.2 (Fin.castAdd r j))).2,
        fun j => x.2 (Fin.natAdd b.m j)) :=
      (append b.n r).symm_apply_eq.2 (congrArg Prod.snd hy).symm
    refine h1.trans ?_
    change _ = append b.n r (A.prodMap (.id ℝ (Fin r → ℝ)) ((append b.n r).symm y))
    rw [h3, hAQ (x.1, fun j => x.2 (Fin.castAdd r j)) u _ hx h2]
    rfl

/-- **The relative sign of two borders** is the one of operators which read them. -/
theorem Reads.relSign_eq [CompleteSpace E] [CompleteSpace F] (h : P.Realises D L)
    (hL : IsFredholm L) {Q₀ : Set (X → ℝ)} {f g : Border X X} (hf : f.IsFraming D U U Q₀)
    (hg : g.IsFraming D U U Q₀) {S : E × (Fin f.m → ℝ) →L[ℝ] F × (Fin f.n → ℝ)}
    {S' : E × (Fin g.m → ℝ) →L[ℝ] F × (Fin g.n → ℝ)} (hS : P.Reads L f.ψ f.Q f.M S)
    (hS' : P.Reads L g.ψ g.Q g.M S') :
    SingularInstanton.relSign D U U Q₀ f g = sign S S' := by
  have hidx := Border.IsFraming.index_eq h.isLinearMap hf hg
  have hlevel : ∀ {b : Border X X} {T : E × (Fin b.m → ℝ) →L[ℝ] F × (Fin b.n → ℝ)}
      (_ : P.Reads L b.ψ b.Q b.M T) {μ ν r : ℕ} (_ : μ = b.m + r) (_ : ν = b.n + r),
      ∃ T' : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ),
        P.Reads L (b.padψ μ) (b.padQ ν) (b.padM μ ν) T' ∧ padded T' = padded T := by
    rintro b T hT _ _ r rfl rfl
    exact ⟨level T r, reads_level hT r, padded_level T r⟩
  obtain ⟨T, h1, h2⟩ := hlevel hS (r := g.m) rfl rfl
  obtain ⟨T', h1', h2'⟩ := hlevel hS' (r := f.m) (add_comm f.m g.m) hidx
  rw [SingularInstanton.relSign_eq h.isLinearMap hf hg (a := g.m) (b := f.m) rfl rfl
    (add_comm f.m g.m) hidx, h1.sign_det_eq_relSign h hL h1' (hf.isUniquelySolvable_pad g.m rfl rfl)
    (hg.isUniquelySolvable_pad f.m (add_comm f.m g.m) hidx), sign, ← h2, ← h2', ← sign,
    sign_eq_relSign h1.isInvertible h1'.isInvertible (h1.toHasVectors.sub_mem h1'.toHasVectors)]

end WeakSpaces

end FurtherProofs.InstantonKnot
