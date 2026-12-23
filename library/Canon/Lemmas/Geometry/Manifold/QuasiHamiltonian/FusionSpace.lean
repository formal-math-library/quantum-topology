/-
The fusion product of finitely many quasi-Hamiltonian spaces.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Comap
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusionProductSpace
import Canon.Lemmas.Manifold.EuclideanTransfer

/-!
# Fusion products of finitely many spaces

## Main results

* `LieGroup.exists_fusionSpace`: the product of finitely many quasi-Hamiltonian spaces and one
  more, given as a fusion product, is the fusion product of all of them, with Euclidean charts.
-/

open Set Function
open scoped Manifold ContDiff

universe u

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (m : OrthogonalStructure I G)

/-- The splitting off of the first of finitely many factors, before one more factor. -/
def splitFirst {n : ℕ} (M : Fin (n + 1) → Type u) [∀ k, TopologicalSpace (M k)] (N : Type u)
    [TopologicalSpace N] : ((∀ k, M k) × N) ≃ₜ M 0 × ((∀ k : Fin n, M k.succ) × N) where
  toFun p := (p.1 0, (fun k => p.1 k.succ, p.2))
  invFun q := (Fin.cons q.1 q.2.1, q.2.2)
  left_inv p := Prod.ext (Fin.cons_self_tail p.1) rfl
  right_inv q := by simp
  continuous_toFun :=
    ((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_pi fun k => (continuous_apply k.succ).comp continuous_fst).prodMk
        continuous_snd)
  continuous_invFun :=
    (continuous_fst.finCons continuous_snd.fst).prodMk continuous_snd.snd

/-- Finitely many quasi-Hamiltonian spaces and one more, whose form is that of the fusion product
of a list, have as fusion product their product, with the fusion product of all the pieces. -/
theorem exists_fusionSpace (hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    ∀ (n : ℕ) (M : Fin n → Type u) [∀ k, TopologicalSpace (M k)] [∀ k, MulAction G (M k)]
      {dim : Fin n → ℕ} [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin (dim k))) (M k)]
      [∀ k, IsManifold (𝓡 (dim k)) ∞ (M k)]
      (σ : ∀ k, (x : M k) → TangentSpace (𝓡 (dim k)) x [⋀^Fin 2]→L[ℝ] ℝ) (Φ : ∀ k, M k → G),
      (∀ k, IsQuasiHamiltonian (𝓡 (dim k)) m (σ k) (Φ k)) →
      ∀ {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [MulAction G N]
      (L : List (((x : N) → TangentSpace (𝓡 d) x [⋀^Fin 2]→L[ℝ] ℝ) × (N → G))),
      (∀ q ∈ L, ContMDiff (𝓡 d) I ∞ q.2) →
      IsQuasiHamiltonian (𝓡 d) m (m.fusionProductForm (𝓡 d) L) (L.map Prod.snd).prod →
      ∃ (D : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin D)) ((∀ k, M k) × N))
        (_ : IsManifold (𝓡 D) ∞ ((∀ k, M k) × N)),
        (∀ k, ContMDiff (𝓡 D) (𝓡 (dim k)) ∞ fun p : (∀ k, M k) × N => p.1 k) ∧
        ContMDiff (𝓡 D) (𝓡 d) ∞ (Prod.snd : (∀ k, M k) × N → N) ∧
        (∀ p (v : TangentSpace (𝓡 D) p),
          (∀ k, mfderiv (𝓡 D) (𝓡 (dim k)) (fun q : (∀ k, M k) × N => q.1 k) p v = 0) →
          mfderiv (𝓡 D) (𝓡 d) (Prod.snd : (∀ k, M k) × N → N) p v = 0 → v = 0) ∧
        (∀ (p : (∀ k, M k) × N) (X : ∀ k, TangentSpace (𝓡 (dim k)) (p.1 k))
          (Y : TangentSpace (𝓡 d) p.2), ∃ v : TangentSpace (𝓡 D) p,
          (∀ k, mfderiv (𝓡 D) (𝓡 (dim k)) (fun q : (∀ k, M k) × N => q.1 k) p v = X k) ∧
            mfderiv (𝓡 D) (𝓡 d) (Prod.snd : (∀ k, M k) × N → N) p v = Y) ∧
        IsQuasiHamiltonian (𝓡 D) m
          (m.fusionProductForm (𝓡 D)
            ((List.ofFn fun k => (Manifold.pullback (𝓡 D) (𝓡 (dim k))
                (fun p : (∀ k, M k) × N => p.1 k) (σ k),
              fun p : (∀ k, M k) × N => Φ k (p.1 k))) ++
            L.map fun q => (Manifold.pullback (𝓡 D) (𝓡 d) Prod.snd q.1, q.2 ∘ Prod.snd)))
          fun p => (List.ofFn fun k => Φ k (p.1 k)).prod * (L.map Prod.snd).prod p.2 := by
  intro n
  induction n with
  | zero =>
    intro M _ _ dim _ _ σ Φ h d N _ _ _ _ L hL hN
    let f : ((∀ k, M k) × N) → N := Prod.snd
    let e' : ((∀ k, M k) × N) ≃ₜ N :=
      { toFun := f
        invFun := fun x => (fun k => k.elim0, x)
        left_inv := fun p => Prod.ext (funext fun k => k.elim0) rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_snd
        continuous_invFun := (continuous_pi fun k => k.elim0).prodMk continuous_id }
    obtain ⟨D, cs, hD, hf, hg⟩ := e'.exists_euclidean_chartedSpace (𝓡 d)
    refine ⟨D, cs, hD, fun k => k.elim0, hf, fun p v _ hv => ?_, fun p X Y => ?_, ?_⟩
    swap
    · refine ⟨mfderiv (𝓡 d) (𝓡 D) e'.symm (e' p) Y, fun k => k.elim0, ?_⟩
      have e := mfderiv_comp_apply_of_eq (I'' := 𝓡 d) (g := e') (f := e'.symm) (e' p)
        (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)
        (e'.symm_apply_apply p) Y
      rw [show (e' ∘ e'.symm : _ → _) = id from funext e'.apply_symm_apply, mfderiv_id] at e
      exact e.symm
    · have e := mfderiv_comp_apply (I'' := 𝓡 D) (g := e'.symm) (f := e') p
        (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _) v
      rw [show (e'.symm ∘ e' : _ → _) = id from funext e'.symm_apply_apply, mfderiv_id] at e
      exact e.trans ((congrArg (mfderiv (𝓡 d) (𝓡 D) e'.symm (e' p)) hv).trans (map_zero _))
    · have hq := hN.comap hf hg e'.symm_apply_apply e'.apply_symm_apply fun k p => rfl
      rw [pullback_fusionProductForm m (hf.mdifferentiable (by simp)) L
        fun q hq => (hL q hq).mdifferentiable (by simp)] at hq
      convert hq using 2 <;> simp [e', f]
  | succ n ih =>
    intro M _ _ dim _ _ σ Φ h d N _ _ _ _ L hL hN
    obtain ⟨D', cs', hD', hev', hsnd', himm', hsur', hQ'⟩ := ih (fun k => M k.succ)
        (dim := fun k => dim k.succ)
      (fun k => σ k.succ) (fun k => Φ k.succ) (fun k => h k.succ) L hL hN
    set L' := (List.ofFn fun k : Fin n => (Manifold.pullback (𝓡 D') (𝓡 (dim k.succ))
        (fun p : (∀ k : Fin n, M k.succ) × N => p.1 k) (σ k.succ),
        fun p : (∀ k : Fin n, M k.succ) × N => Φ k.succ (p.1 k))) ++
      L.map fun q => (Manifold.pullback (𝓡 D') (𝓡 d) Prod.snd q.1, q.2 ∘ Prod.snd) with hL'
    have hQ := isQuasiHamiltonian_fusionProduct m hm (𝓡 (dim 0)) (𝓡 D') (σ 0) (Φ 0)
      _ _ (h 0) hQ'
    obtain ⟨D, cs, hD, hf, hg⟩ :=
      (splitFirst M N).exists_euclidean_chartedSpace ((𝓡 (dim 0)).prod (𝓡 D'))
    have hf₁ : ContMDiff (𝓡 D) (𝓡 (dim 0)) ∞ fun p : (∀ k, M k) × N => p.1 0 :=
      contMDiff_fst.comp hf
    have hf₂ : ContMDiff (𝓡 D) (𝓡 D') ∞
        fun p : (∀ k, M k) × N => ((fun k : Fin n => p.1 k.succ), p.2) :=
      contMDiff_snd.comp hf
    refine ⟨D, cs, hD, ?_, hsnd'.comp hf₂, fun p v hv hv' => ?_, fun p X Y => ?_, ?_⟩
    · exact Fin.cases hf₁ fun k => (hev' k).comp hf₂
    · let e := splitFirst M N
      have hd₂ := hf₂.mdifferentiable (n := ∞) (by simp)
      have h2 : mfderiv (𝓡 D) (𝓡 D')
          (fun q : (∀ k, M k) × N => ((fun k : Fin n => q.1 k.succ), q.2)) p v = 0 := by
        refine himm' _ _ (fun k => ?_) ?_
        · exact (mfderiv_comp_apply (I'' := 𝓡 (dim k.succ)) p ((hev' k).mdifferentiable (by simp) _)
            (hd₂ p) v).symm.trans (hv k.succ)
        · exact (mfderiv_comp_apply (I'' := 𝓡 d) p (hsnd'.mdifferentiable (by simp) _)
            (hd₂ p) v).symm.trans hv'
      have h0 : mfderiv (𝓡 D) ((𝓡 (dim 0)).prod (𝓡 D')) e p v = 0 := by
        rw [show (e : (∀ k, M k) × N → _) = fun q => (q.1 0, ((fun k : Fin n => q.1 k.succ), q.2))
          from rfl, ((hf₁.mdifferentiable (by simp) p).hasMFDerivAt.prodMk
            (hd₂ p).hasMFDerivAt).mfderiv]
        exact Prod.ext (hv 0) h2
      have e1 := mfderiv_comp_apply (I'' := 𝓡 D) (g := e.symm) (f := e) p
        (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _) v
      rw [show (e.symm ∘ e : _ → _) = id from funext e.symm_apply_apply, mfderiv_id] at e1
      exact e1.trans ((congrArg (mfderiv _ (𝓡 D) e.symm (e p)) h0).trans (map_zero _))
    · let e := splitFirst M N
      have hd₂ := hf₂.mdifferentiable (n := ∞) (by simp)
      obtain ⟨v', hv', hv''⟩ :=
        hsur' ((fun k : Fin n => p.1 k.succ), p.2) (fun k => X k.succ) Y
      let v := mfderiv ((𝓡 (dim 0)).prod (𝓡 D')) (𝓡 D) e.symm (e p) (X 0, v')
      have hv : mfderiv (𝓡 D) ((𝓡 (dim 0)).prod (𝓡 D')) e p v = (X 0, v') := by
        have c := mfderiv_comp_apply_of_eq (I'' := (𝓡 (dim 0)).prod (𝓡 D')) (g := e) (f := e.symm)
          (e p) (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)
          (e.symm_apply_apply p) (X 0, v')
        rw [show (e ∘ e.symm : _ → _) = id from funext e.apply_symm_apply, mfderiv_id] at c
        exact c.symm
      rw [show (e : (∀ k, M k) × N → _) = fun q => (q.1 0, ((fun k : Fin n => q.1 k.succ), q.2))
        from rfl, ((hf₁.mdifferentiable (by simp) p).hasMFDerivAt.prodMk
          (hd₂ p).hasMFDerivAt).mfderiv] at hv
      refine ⟨v, ?_, ?_⟩
      · refine Fin.cases (congrArg Prod.fst hv) fun k => ?_
        refine ((mfderiv_comp_apply (I'' := 𝓡 (dim k.succ)) p ((hev' k).mdifferentiable (by simp) _)
          (hd₂ p) v).trans ?_)
        exact (congrArg (mfderiv (𝓡 D') (𝓡 (dim k.succ)) _ _) (congrArg Prod.snd hv)).trans (hv' k)
      · refine ((mfderiv_comp_apply (I'' := 𝓡 d) p (hsnd'.mdifferentiable (by simp) _)
          (hd₂ p) v).trans ?_)
        exact (congrArg (mfderiv (𝓡 D') (𝓡 d) Prod.snd _) (congrArg Prod.snd hv)).trans hv''
    · let e := splitFirst M N
      have hq := hQ.comap hf hg e.symm_apply_apply e.apply_symm_apply fun k p => rfl
      have hfd := hf.mdifferentiable (n := ∞) (by simp)
      have hΦ₀ := (h 0).contMDiff_momentMap
      have hΦ' := hQ'.contMDiff_momentMap
      have hd₁' : MDifferentiable ((𝓡 (dim 0)).prod (𝓡 D')) I
          (fun p : M 0 × ((∀ k : Fin n, M k.succ) × N) => Φ 0 p.1) :=
        (hΦ₀.comp contMDiff_fst).mdifferentiable (by simp)
      have hd₂' : MDifferentiable ((𝓡 (dim 0)).prod (𝓡 D')) I
          (fun p : M 0 × ((∀ k : Fin n, M k.succ) × N) =>
            (List.ofFn fun k => Φ k.succ (p.2.1 k)).prod * (L.map Prod.snd).prod p.2.2) :=
        (hΦ'.comp contMDiff_snd).mdifferentiable (by simp)
      rw [pullback_fusionForm m hfd _ hd₁' hd₂'] at hq
      have hσ : Manifold.pullback (𝓡 D) ((𝓡 (dim 0)).prod (𝓡 D')) e
          (fun p : M 0 × ((∀ k : Fin n, M k.succ) × N) =>
            (σ 0 p.1).compContinuousLinearMap
                (mfderiv ((𝓡 (dim 0)).prod (𝓡 D')) (𝓡 (dim 0)) Prod.fst p) +
              (m.fusionProductForm (𝓡 D') L' p.2).compContinuousLinearMap
                (mfderiv ((𝓡 (dim 0)).prod (𝓡 D')) (𝓡 D') Prod.snd p)) =
          Manifold.pullback (𝓡 D) (𝓡 (dim 0)) (fun p : (∀ k, M k) × N => p.1 0) (σ 0) +
            Manifold.pullback (𝓡 D) (𝓡 D')
              (fun p : (∀ k, M k) × N => ((fun k : Fin n => p.1 k.succ), p.2))
              (m.fusionProductForm (𝓡 D') L') := by
        show Manifold.pullback (𝓡 D) ((𝓡 (dim 0)).prod (𝓡 D')) e
          (Manifold.pullback _ (𝓡 (dim 0)) Prod.fst (σ 0) +
            Manifold.pullback _ (𝓡 D') Prod.snd (m.fusionProductForm (𝓡 D') L')) = _
        rw [Manifold.pullback_add, ← Manifold.pullback_comp_form mdifferentiable_fst hfd,
          ← Manifold.pullback_comp_form mdifferentiable_snd hfd]
        rfl
      have hL'd : ∀ q ∈ L', MDifferentiable (𝓡 D') I q.2 := by
        simp only [hL', List.mem_append, List.mem_ofFn, List.mem_map]
        rintro _ (⟨k, rfl⟩ | ⟨q, hq, rfl⟩)
        · exact ((h k.succ).contMDiff_momentMap.comp (hev' k)).mdifferentiable (by simp)
        · exact ((hL q hq).comp hsnd').mdifferentiable (by simp)
      rw [hσ, pullback_fusionProductForm m (hf₂.mdifferentiable (by simp)) L' hL'd] at hq
      have hT : (List.ofFn fun k : Fin (n + 1) => (Manifold.pullback (𝓡 D) (𝓡 (dim k))
            (fun p : (∀ k, M k) × N => p.1 k) (σ k), fun p : (∀ k, M k) × N => Φ k (p.1 k))) ++
          L.map (fun q => (Manifold.pullback (𝓡 D) (𝓡 d) Prod.snd q.1, q.2 ∘ Prod.snd)) =
        (Manifold.pullback (𝓡 D) (𝓡 (dim 0)) (fun p : (∀ k, M k) × N => p.1 0) (σ 0),
            fun p : (∀ k, M k) × N => Φ 0 (p.1 0)) ::
          L'.map fun q => (Manifold.pullback (𝓡 D) (𝓡 D')
            (fun p : (∀ k, M k) × N => ((fun k : Fin n => p.1 k.succ), p.2)) q.1,
            q.2 ∘ fun p : (∀ k, M k) × N => ((fun k : Fin n => p.1 k.succ), p.2)) := by
        simp only [hL', List.ofFn_succ, List.cons_append, List.map_append, List.map_ofFn,
          List.map_map]
        refine congrArg (List.cons _) (congrArg₂ (· ++ ·) (List.ofFn_inj.2 (funext fun k => ?_))
          (List.map_congr_left fun q _ => ?_))
        · exact Prod.ext (Manifold.pullback_comp_form ((hev' k).mdifferentiable (by simp))
            (hf₂.mdifferentiable (by simp)) (σ k.succ)) rfl
        · exact Prod.ext (Manifold.pullback_comp_form (hsnd'.mdifferentiable (by simp))
            (hf₂.mdifferentiable (by simp)) q.1) rfl
      rw [hT, OrthogonalStructure.fusionProductForm]
      convert hq using 2
      · rfl
      · funext p
        simp [splitFirst, Pi.list_prod_apply, hL', List.map_ofFn, Function.comp_def]
      · simp [splitFirst, List.ofFn_succ, mul_assoc]

end LieGroup

end
