/-
The trace of a cabled braid as a sum over the simple summands of the cables.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.BlockTensor
import Canon.Lemmas.QuantumInvariant.LinkValueUnique

/-!
# Cables as sums over simple summands

Let the cable on the component `k` of a closed braid have `sz k` strands, and let the tensor
power of that size be the sum of summands with the inclusions `A` and the projections `B`. The
twisted trace of the operator of the cabled braid is the sum, over the choices of one summand for
every component, of the state sums of the closed braid coloured by the summands.

## Main results

* `FurtherTheory.Sl2LevelThree.trace_cableBraid_eq_sum`: the expansion.
-/

namespace FurtherTheory.Sl2LevelThree

open QuantumGroup QuantumInvariant IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {s : Kˣ} {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Inhabited ι] [Fintype σ] [DecidableEq σ]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix σ σ K}

variable (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
  (hρ : IsHighestWeightSum C s ρ col) {c : Matrix (ι × ι) (ι × ι) K}
  (hc : IsUnit c.det) (hbr : IsBraiding C s ρ c)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
  {col' : σ → I → ℤ} (hρ' : IsHighestWeightSum C s ρ' col') {w₀ : List I}
  (hw₀ : C.IsLongestWord w₀) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {sz p : ReshetikhinTuraev.Component w → ℕ}
  {wt : (Σ k, Fin (p k)) → I → ℤ}
  {A : ∀ ℓ : Σ k, Fin (p k), Matrix (Fin (sz ℓ.1) → ι) σ K}
  {B : ∀ ℓ : Σ k, Fin (p k), Matrix σ (Fin (sz ℓ.1) → ι) K}
  (hA : ∀ ℓ u, tensorPowRep C s ρ (sz ℓ.1) u * A ℓ = A ℓ * ρ' u)
  (hAwt : ∀ ℓ f q, col' q ≠ wt ℓ → A ℓ f q = 0)
  (hBA : ∀ ℓ, B ℓ * A ℓ = Matrix.diagonal fun q => if col' q = wt ℓ then 1 else 0)
  (horth : ∀ k i j, i ≠ j → B ⟨k, i⟩ * A ⟨k, j⟩ = 0)
  (hsum : ∀ k, ∑ j : Fin (p k), A ⟨k, j⟩ * B ⟨k, j⟩ =
    (1 : Matrix (Fin (sz k) → ι) (Fin (sz k) → ι) K))

omit [Fintype ι] [DecidableEq ι] [Inhabited ι] [Fintype σ] [DecidableEq σ] in
/-- A tensor product with a factor zero is zero. -/
theorem piKron_eq_zero {m : ℕ} {α β : Fin m → Type*} {X : ∀ j, Matrix (α j) (β j) K} {j : Fin m}
    (h : X j = 0) : piKron X = 0 := by
  ext f g
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h]; rfl)

include hq hρ hc hbr hybe hρ' hw₀ hA hAwt hBA horth hsum in
/-- **The cable is the sum over the summands.** -/
theorem trace_cableBraid_eq_sum {M : ℕ}
    (hM : ∑ a, sz (ReshetikhinTuraev.Component.mk w a) = M)
    [Fintype (∀ k, Fin (p k))] :
    ((powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) :
        Matrix (Fin M → ι) (Fin M → ι) K) *
      (braidOp c hc hybe M (Braid.cableBraid
        (fun a => sz (ReshetikhinTuraev.Component.mk w a)) hM w (Equiv.refl _))).unop).trace =
      ∑ g : ∀ k, Fin (p k), braidValue C s ρ' col' (braiding C s ρ' ρ' w₀) w
        fun k μ => if wt ⟨k, g k⟩ = μ then 1 else 0 := by
  classical
  set κ : (∀ a, Fin (p (ReshetikhinTuraev.Component.mk w a))) → Fin n → Σ k, Fin (p k) :=
    fun f a => ⟨ReshetikhinTuraev.Component.mk w a, f a⟩ with hκ
  set m : (Σ k, Fin (p k)) → ℕ := fun ℓ => sz ℓ.1 with hm
  set cS := braiding C s ρ' ρ' w₀ with hcS
  set G : Matrix (Fin M → ι) (Fin M → ι) K :=
    powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) with hG
  set G' : Matrix (Fin n → σ) (Fin n → σ) K :=
    powOp (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) with hG'
  set T := (braidOp c hc hybe M (Braid.cableBraid
        (fun a => sz (ReshetikhinTuraev.Component.mk w a)) hM w (Equiv.refl _))).unop with hT
  set 𝔸 := fun f => cableMat m A M (κ f) with h𝔸
  set 𝔹 := fun f => (cableMat m (fun ℓ => (B ℓ).transpose) M (κ f)).transpose with h𝔹
  have hMκ : ∀ f, ∑ a, m (κ f a) = M := fun f => hM
  -- the summands add up to the identity
  have hone : ∑ f, 𝔸 f * 𝔹 f = 1 := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [h𝔸, h𝔹, cableMat_mul_cableMat_transpose m _ (hMκ _)]
    simp only [Matrix.submatrix_apply, piKron, Matrix.of_apply]
    refine Eq.trans (Finset.sum_congr rfl fun f _ => rfl)
      ((Fintype.prod_sum (κ := fun a => Fin (p (ReshetikhinTuraev.Component.mk w a)))
        (fun a j => (A ⟨ReshetikhinTuraev.Component.mk w a, j⟩ *
          B ⟨ReshetikhinTuraev.Component.mk w a, j⟩)
          (bundleSplit (fun a => sz (ReshetikhinTuraev.Component.mk w a)) hM x a)
          (bundleSplit (fun a => sz (ReshetikhinTuraev.Component.mk w a)) hM y a))).symm.trans ?_)
    simp only [← Matrix.sum_apply, hsum, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ,
      forall_true_left]
    refine if_congr ?_ rfl rfl
    rw [← funext_iff]
    exact (bundleSplit _ hM).injective.eq_iff
  -- the images of the choices
  have hmk : ∀ a, ReshetikhinTuraev.Component.mk w ((Braid.strandPerm w)⁻¹ a) =
      ReshetikhinTuraev.Component.mk w a := fun a => by
    conv_rhs => rw [show a = Braid.strandPerm w ((Braid.strandPerm w)⁻¹ a) from
      ((Braid.strandPerm w).apply_symm_apply a).symm, ReshetikhinTuraev.Component.mk_strandPerm]
  have hex : ∀ f a, ∃ j, κ f ((Braid.strandPerm w)⁻¹ a) =
      ⟨ReshetikhinTuraev.Component.mk w a, j⟩ := by
    intro f a
    have key : ∀ ℓ : Σ k, Fin (p k), ∀ k, ℓ.1 = k → ∃ j, ℓ = ⟨k, j⟩ := by
      rintro ⟨k, j⟩ _ rfl
      exact ⟨j, rfl⟩
    exact key _ _ (hmk a)
  choose next hnext using hex
  have hTA : ∀ f, T * 𝔸 f = 𝔸 (next f) * wordOp cS w := by
    intro f
    have h := braidOp_cableBraid_mul_cableMat m hq hρ hc hbr hybe hρ' hw₀ hA hAwt (κ f) (hMκ f) w
      (Equiv.refl _)
    rw [show κ f ∘ (Equiv.refl (Fin n)).symm ∘ ⇑(Braid.strandPerm w)⁻¹ = κ (next f) from
      funext fun a => hnext f a] at h
    exact h
  have hGA : ∀ f, G * 𝔸 f = 𝔸 f * G' := fun f => by
    refine powOp_mul_cableMat m (κ f) (hMκ f) A fun ℓ => ?_
    rw [← tensorPowRep_K]
    exact hA ℓ _
  have hprod : ∀ f f', 𝔹 f * 𝔸 f' = piKron fun a => B (κ f a) * A (κ f' a) := fun f f' => by
    simp only [h𝔸, h𝔹]
    rw [cableMat_eq_piKron m _ (hMκ f), cableMat_eq_piKron m _ (hMκ f'),
      Matrix.transpose_submatrix]
    refine ((Matrix.submatrix_mul_equiv _ _ _ _ _).trans (Matrix.submatrix_id_id _)).trans ?_
    rw [← piKron_mul]
    rfl
  -- a choice that is not kept by the braid contributes nothing
  have hterm : ∀ f, (G * T * (𝔸 f * 𝔹 f)).trace =
      if next f = f then (colourProj col' (wt ∘ κ f) * (G' * wordOp cS w)).trace else 0 := by
    intro f
    have h1 : (G * T * (𝔸 f * 𝔹 f)).trace = (𝔹 f * 𝔸 (next f) * (G' * wordOp cS w)).trace := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc G, hTA, ← Matrix.mul_assoc G, hGA,
        Matrix.trace_mul_comm, Matrix.mul_assoc (𝔸 _), Matrix.mul_assoc]
    rw [h1, hprod]
    split_ifs with hf
    · rw [hf, funext fun a => hBA (κ f a), piKron_diagonal, colourProj]
      congr 3
      funext x
      simp only [Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff,
        Function.comp_apply]
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
      rw [piKron_eq_zero (j := a) (horth _ _ _ (Ne.symm ha)), Matrix.zero_mul, Matrix.trace_zero]
  have hexpand : (G * T).trace = ∑ f, (G * T * (𝔸 f * 𝔹 f)).trace := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hone, Matrix.mul_one]
  rw [hexpand]
  simp only [hterm]
  rw [← Finset.sum_filter]
  -- the choices kept by the braid are the choices on the components
  have himg : (Finset.univ.filter fun f => next f = f) = Finset.univ.image
      fun g : ∀ k, Fin (p k) => fun a => g (ReshetikhinTuraev.Component.mk w a) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      have hκπ : ∀ a, κ f (Braid.strandPerm w a) = κ f a := fun a => by
        have h := hnext f (Braid.strandPerm w a)
        rw [hf, show (Braid.strandPerm w)⁻¹ (Braid.strandPerm w a) = a from
          (Braid.strandPerm w).symm_apply_apply a] at h
        exact h.symm
      have hg : ∀ k, ∃ j, κ f (Function.surjInv (ReshetikhinTuraev.Component.mk_surjective w) k) =
          ⟨k, j⟩ := by
        intro k
        have key : ∀ ℓ : Σ k, Fin (p k), ℓ.1 = k → ∃ j, ℓ = ⟨k, j⟩ := by
          rintro ⟨k', j⟩ rfl
          exact ⟨j, rfl⟩
        exact key _ (Function.surjInv_eq (ReshetikhinTuraev.Component.mk_surjective w) k)
      choose g hg using hg
      refine ⟨g, funext fun a => ?_⟩
      have h := (hg (ReshetikhinTuraev.Component.mk w a)).symm.trans
        (Braid.labelling_eq_of_sameCycle hκπ
          ((ReshetikhinTuraev.Component.mk_eq_mk_iff w _ a).1 (Function.surjInv_eq _ _)))
      exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
    · rintro ⟨g, rfl⟩
      funext a
      have h := hnext (fun a => g (ReshetikhinTuraev.Component.mk w a)) a
      simp only [hκ, Sigma.mk.inj_iff] at h
      exact ((congr_arg_heq g h.1).symm.trans h.2).symm |> eq_of_heq
  rw [himg, Finset.sum_image fun g _ g' _ h => funext fun k => by
    obtain ⟨a, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w k
    exact congrFun h a]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨hexch, -⟩ := braiding_exchange_and_isUnit C s ρ' hq hρ' w₀ hw₀
  exact (braidValue_eq_trace_colourProj C s ρ'
    (fun a b h => by_contra fun hab => h (hρ'.1 _ a b hab)) hexch w
    fun k => wt ⟨k, g k⟩).symm

end FurtherTheory.Sl2LevelThree
