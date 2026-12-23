import Canon.Lemmas.FurtherTheory.StolzTeichner.Conjugation
import Canon.Lemmas.FurtherTheory.StolzTeichner.LoopClass
import Canon.FurtherNotions.CommutativeRingSpectrum

/-!
# Products of loops in an orthogonal ring spectrum

The product `p · q : Iᵈ⁺ᵉ → R_{n+m}` of loops `p : Iᵈ → R_n` and `q : Iᵉ → R_m` respects homotopies
and concatenations of loops.
-/

open CategoryTheory OnePoint FurtherNotions

noncomputable section

namespace FurtherTheory

variable (R : OrthogonalRing) {n m d e : ℕ}

theorem mul_heq {k k' : ℕ} (e : k = k') (h : n + m = k) (h' : n + m = k') (x : R.X n)
    (y : R.X m) : HEq (R.μ n m k h x y) (R.μ n m k' h' x y) := by
  subst e
  rfl

theorem castAdd_ne_natAdd (i : Fin d) (j : Fin e) : Fin.castAdd e i ≠ Fin.natAdd d j :=
  Fin.ne_of_val_ne (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)

theorem mulLoop_transAt_left (p p' : GenLoop (Fin d) (R.X n) (R.base n))
    (q : GenLoop (Fin e) (R.X m) (R.base m)) (i : Fin d) :
    R.mulLoop (GenLoop.transAt i p p') q =
      GenLoop.transAt (Fin.castAdd e i) (R.mulLoop p q) (R.mulLoop p' q) := by
  refine GenLoop.ext _ _ fun t => ?_
  have h1 (v : unitInterval) : (fun j => Function.update t (Fin.castAdd e i) v (Fin.castAdd e j)) =
      Function.update (fun j => t (Fin.castAdd e j)) i v :=
    Function.update_comp_eq_of_injective t (Fin.castAdd_injective d e) i v
  have h2 (v : unitInterval) : (fun j => Function.update t (Fin.castAdd e i) v (Fin.natAdd d j)) =
      fun j => t (Fin.natAdd d j) :=
    funext fun j => Function.update_of_ne (castAdd_ne_natAdd i j).symm _ _
  show R.μ n m (n + m) rfl (GenLoop.transAt i p p' fun j => t (Fin.castAdd e j)) _ = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · show _ = R.μ n m (n + m) rfl (p _) (q _)
    rw [h1, h2]
  · show _ = R.μ n m (n + m) rfl (p' _) (q _)
    rw [h1, h2]

theorem mulLoop_transAt_right (p : GenLoop (Fin d) (R.X n) (R.base n))
    (q q' : GenLoop (Fin e) (R.X m) (R.base m)) (j : Fin e) :
    R.mulLoop p (GenLoop.transAt j q q') =
      GenLoop.transAt (Fin.natAdd d j) (R.mulLoop p q) (R.mulLoop p q') := by
  refine GenLoop.ext _ _ fun t => ?_
  have h1 (v : unitInterval) : (fun i => Function.update t (Fin.natAdd d j) v (Fin.castAdd e i)) =
      fun i => t (Fin.castAdd e i) :=
    funext fun i => Function.update_of_ne (castAdd_ne_natAdd i j) _ _
  have h2 (v : unitInterval) : (fun i => Function.update t (Fin.natAdd d j) v (Fin.natAdd d i)) =
      Function.update (fun i => t (Fin.natAdd d i)) j v :=
    Function.update_comp_eq_of_injective t (Fin.natAdd_injective e d) j v
  show R.μ n m (n + m) rfl _ (GenLoop.transAt j q q' fun i => t (Fin.natAdd d i)) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · show _ = R.μ n m (n + m) rfl (p _) (q _)
    rw [h1, h2]
  · show _ = R.μ n m (n + m) rfl (p _) (q' _)
    rw [h1, h2]

theorem mulLoop_homotopic {p p' : GenLoop (Fin d) (R.X n) (R.base n)}
    {q q' : GenLoop (Fin e) (R.X m) (R.base m)} (hp : GenLoop.Homotopic p p')
    (hq : GenLoop.Homotopic q q') : GenLoop.Homotopic (R.mulLoop p q) (R.mulLoop p' q') := by
  obtain ⟨H⟩ := hp
  obtain ⟨K⟩ := hq
  exact ⟨{
    toFun := fun z => R.μ n m (n + m) rfl (H (z.1, fun i => z.2 (Fin.castAdd e i)))
      (K (z.1, fun i => z.2 (Fin.natAdd d i)))
    continuous_toFun := R.continuous_mul rfl
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply (Fin.castAdd e i)).comp continuous_snd)))
      (K.continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply (Fin.natAdd d i)).comp continuous_snd)))
    map_zero_left := fun t => congrArg₂ (R.μ n m (n + m) rfl) (H.apply_zero _) (K.apply_zero _)
    map_one_left := fun t => congrArg₂ (R.μ n m (n + m) rfl) (H.apply_one _) (K.apply_one _)
    prop' := fun s t ht => ((R.mulLoop
      ⟨⟨fun x => H (s, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        fun x hx => (H.eq_fst s hx).trans (p.2 x hx)⟩
      ⟨⟨fun x => K (s, x), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        fun x hx => (K.eq_fst s hx).trans (q.2 x hx)⟩).2 t ht).trans
          ((R.mulLoop p q).2 t ht).symm }⟩

end FurtherTheory
