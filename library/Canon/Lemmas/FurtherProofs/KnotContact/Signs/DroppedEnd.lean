/-
The sign of the linearised equation of a disc when the variations at one puncture are dropped.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.DroppedUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PairOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RelativeSigns

/-!
# A dropped end

The linearised equation of a disc may do without the variations at one puncture, if there are
solutions that give these variations.

## Main results

* `KnotContact.isFraming_dropUnknowns`: framings with fewer unknowns.
* `KnotContact.FramedTarget.HasSign.dropEnd`: the variations at one puncture are dropped.
-/

open FarFloer.Taubes FloerAnalysis.Orientation Set SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

section Border

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 U1 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- There are framings without the unknowns `η` if solutions `w` express these by the other ones. -/
theorem isFraming_dropUnknowns (hU : U0 ≤ U1) (hD : IsLinearMap ℝ fun u : U1 => D u) {a c n : ℕ}
    {e ζ : Fin a → U} (he : ∀ j, e j ∈ U1) (heT : ∀ j, D (e j) ∈ T0)
    {M : Matrix (Fin a) (Fin a) ℝ} (hM : M.det ≠ 0)
    (hζ : ∀ j, ζ j - ∑ i, M i j • e i ∈ U0) {η : Fin c → U} (hη : ∀ l, η l ∈ U1)
    {v : Fin n → U} {B : Matrix (Fin a) (Fin n) ℝ} (hv : ∀ i, v i - ∑ j, B j i • ζ j ∈ U0)
    (hDv : ∀ i, D (v i) = 0) {w : Fin c → U} {B' : Matrix (Fin a) (Fin c) ℝ}
    {A : Matrix (Fin c) (Fin c) ℝ}
    (hw : ∀ l, w l - ∑ j, B' j l • ζ j - ∑ m, A m l • η m ∈ U0) (hDw : ∀ l, D (w l) = 0)
    (hA : A.det ≠ 0) {Q : U → Fin (n + c) → ℝ}
    (hQ : IsLinearMap ℝ Q) (hQζ : ∀ j, Q (ζ j) = 0) (hQη : ∀ l, Q (η l) = 0)
    (hdet : (Matrix.of fun i b => Q (Fin.append v w b) i).det ≠ 0)
    {Q' : U → Fin n → ℝ} (hQ' : IsLinearMap ℝ Q') (hQe : ∀ j, Q' (e j) = 0)
    (hQ0 : ∀ i, (fun u => Q' u i) ∈ Q0) (hdet' : (Matrix.of fun i b => Q' (v b) i).det ≠ 0)
    (hf : Border.IsFraming (⟨a + c, n + c, fun j => D (Fin.append ζ η j), Q, 0⟩ : Border U T)
      D U0 T0 Q0) :
    Border.IsFraming (⟨a, n, fun j => D (e j), Q', 0⟩ : Border U T) D U0 T0 Q0 := by
  obtain ⟨L, hL⟩ := (IsLinearMap.mk' _ hD).exists_extend
  have hL {u : U} (hu : u ∈ U1) : L u = D u := LinearMap.congr_fun hL ⟨u, hu⟩
  refine isFraming_of_injective (hD := ⟨fun u v => ?_, fun c u => ?_⟩) hf
    (show n + (a + c) = n + c + a by omega) heT hQ0 (fun u _ v _ => hQ'.map_add u v)
    (fun c u _ => hQ'.map_smul c u) ?_
  · exact hD.map_add ⟨u, hU u.2⟩ ⟨v, hU v.2⟩
  · exact hD.map_smul c ⟨u, hU u.2⟩
  rintro ⟨u, p⟩ hu hp
  change u ∈ U0 at hu
  obtain ⟨hp1, hp2⟩ : D u + ∑ j, p j • D (e j) = 0 ∧
    Q' u + (0 : Matrix (Fin n) (Fin a) ℝ).mulVec p = 0 := Prod.mk.inj hp
  rw [Matrix.zero_mulVec, add_zero] at hp2
  let π := U0.mkQ
  have hπ {u v : U} : π u = π v ↔ u - v ∈ U0 := Submodule.Quotient.eq U0
  have hC {m m' : ℕ} {f : Fin m → U ⧸ U0} {g : Fin m' → U ⧸ U0} {X : Matrix (Fin m) (Fin m') ℝ}
      (h : ∀ j, g j = ∑ i, X i j • f i) (b : Fin m' → ℝ) :
      ∑ j, b j • g j = ∑ i, (X.mulVec b) i • f i := by
    simp only [h, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h1 (j) : π (ζ j) = ∑ i, M i j • π (e i) := by simpa using hπ.2 (hζ j)
  have h2 (i) : π (v i) = ∑ j, B j i • π (ζ j) := by simpa using hπ.2 (hv i)
  have h3 (l) : π (w l) = ∑ j, B' j l • π (ζ j) + ∑ m, A m l • π (η m) := by
    have h := hw l
    rw [sub_sub, ← hπ] at h
    simpa using h
  obtain ⟨q, rfl⟩ : ∃ q : U →ₗ[ℝ] Fin (n + c) → ℝ, q = Q := ⟨hQ.mk' Q, rfl⟩
  obtain ⟨q', rfl⟩ : ∃ q : U →ₗ[ℝ] Fin n → ℝ, q = Q' := ⟨hQ'.mk' Q', rfl⟩
  have hmem {m : ℕ} {f : Fin m → U} (hf : ∀ j, f j ∈ U1) {b : Fin m → ℝ} {u : U}
      (hu : u - ∑ j, b j • f j ∈ U1) : u ∈ U1 := by
    simpa using U1.add_mem hu (U1.sum_mem (t := .univ) fun j _ => U1.smul_mem (b j) (hf j))
  have hζ1 (j) : ζ j ∈ U1 := hmem he (hU (hζ j))
  have hψ (j) : D (Fin.append ζ η j) = L (Fin.append ζ η j) := by
    induction j using Fin.addCases <;> simp [hL, hζ1, hη]
  have key {y : U} (hy : L y = 0) (hqy : q y = 0) {b : Fin a → ℝ} {b' : Fin c → ℝ}
      (h : π y = ∑ j, b j • π (ζ j) + ∑ l, b' l • π (η l)) : y = 0 ∧ b = 0 ∧ b' = 0 := by
    have h4 : y - (∑ j, b j • ζ j + ∑ l, b' l • η l) ∈ U0 := hπ.1 (by simpa using h)
    have h5 := (existsUnique_solution hf T0.zero_mem 0).unique
      (y₁ := (y - (∑ j, b j • ζ j + ∑ l, b' l • η l), Fin.append b b')) (y₂ := 0)
      ⟨h4, ?_, ?_⟩ ⟨U0.zero_mem, ?_, map_zero q⟩
    · obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
      have hb : b = 0 := funext fun j => by simpa using congrFun h7 (Fin.castAdd c j)
      have hb' : b' = 0 := funext fun j => by simpa using congrFun h7 (Fin.natAdd a j)
      simpa [hb, hb'] using h6
    · simp [← hL (hU h4), hψ, Fin.sum_univ_add, hy]
    · simp [hqy, hQζ, hQη]
    · simpa using (hL U1.zero_mem).symm
  let y : U := u + ∑ j, p j • e j
  have hy : L y = 0 := by simp [y, hL, hU hu, he, hp1]
  have hy' : q' y = 0 := by simp [y, hQe, hp2]
  have hvw (b) : L (Fin.append v w b) = 0 := by
    induction b using Fin.addCases with
    | left i => simp [hL (hmem hζ1 (hU (hv i))), hDv]
    | right l =>
      have h : w l - ∑ j, B' j l • ζ j ∈ U1 := hmem hη (hU (hw l))
      simp [hL (hmem hζ1 h), hDw]
  let b := (Matrix.of fun i b => q (Fin.append v w b) i)⁻¹.mulVec (q y)
  have hb : q (∑ j, b j • Fin.append v w j) = q y := by
    have h : (Matrix.of fun i b => q (Fin.append v w b) i).mulVec b = q y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]
    rw [← h]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have h4 : ∑ j, (M⁻¹.mulVec p) j • π (ζ j) = ∑ j, p j • π (e j) := by
    rw [hC h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM.isUnit, Matrix.one_mulVec]
  obtain ⟨h5, h6, h7⟩ := key (y := y - ∑ j, b j • Fin.append v w j)
    (b := M⁻¹.mulVec p - B.mulVec (fun i => b (Fin.castAdd c i)) -
      B'.mulVec fun l => b (Fin.natAdd n l)) (b' := -A.mulVec fun l => b (Fin.natAdd n l))
    (by simp [hy, hvw]) (by rw [map_sub, hb, sub_self]) (by
      have hu' : π u = 0 := (Submodule.Quotient.mk_eq_zero U0).2 hu
      simp only [Pi.sub_apply, Pi.neg_apply, sub_smul, neg_smul, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, h4, ← hC h2, ← hC (fun _ => rfl), y, map_sub, map_add, map_sum,
        map_smul, hu', Fin.sum_univ_add, Fin.append_left, Fin.append_right, h3, smul_add,
        Finset.sum_add_distrib]
      abel)
  have hb2 : (fun l => b (Fin.natAdd n l)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hA (neg_eq_zero.1 h7)
  have hb1 : (fun i => b (Fin.castAdd c i)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hdet' ?_
    rw [← hy', sub_eq_zero.1 h5]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm, Fin.sum_univ_add, congrFun hb2]
  have hp0 : p = 0 := by
    rw [hb1, hb2, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero, sub_zero] at h6
    rw [← Matrix.one_mulVec p, ← Matrix.mul_nonsing_inv M hM.isUnit, ← Matrix.mulVec_mulVec, h6,
      Matrix.mulVec_zero]
  have hy0 : y = 0 := by
    rw [sub_eq_zero.1 h5]
    simp [Fin.sum_univ_add, congrFun hb1, congrFun hb2]
  exact Prod.ext (by simpa [y, hp0] using hy0) hp0

end Border

namespace FramedTarget

/-- **The variations at one puncture are dropped.**  Here `s` orient the linearised equation of a
disc, the unknowns `e j` take the place of the variations at the other punctures, and the solutions
`w` give the variations at the puncture `d`. -/
theorem HasSign.dropEnd {T : FramedTarget} {k n : ℕ} {i : ℤ} {x : Fin (k + 1) → ℝ}
    {u : ℂ → Phase} {r : Vec} {top : EndOperator} {E : Fin (k + 1) → EndOperator}
    {r' : Fin (k + 1) → Vec} {s : Fin (n + 2) → ℂ → Vec} {σ τ : ℤˣ}
    (hσ : T.HasSign x u r s top E σ) (hs : ∀ i, T.IsSolution x u r (s i))
    (hev : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hP : (T.problem x u r).HasIndex i) (htop : top.IsCap r) (hE : ∀ i, (E i).IsCap (r' i))
    (hends : (T.problem x u r).HasEnds top E) (d : Fin (k + 1)) {e : Fin (k * 2) → ℂ → Vec}
    (he0 : ∃ η > 0, ∀ j, ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) →
      dbarOperator x (T.potential u) (e j) z = 0)
    (heT : ∀ j, dbarOperator x (T.potential u) (e j) ∈ discTargets x)
    (hes : ∀ j, ContDiffOn ℝ ∞ (e j) (puncturedHalf x))
    {M : Matrix (Fin (k * 2)) (Fin (k * 2)) ℝ} (hM : 0 < M.det)
    (he : ∀ j : Fin (k * 2), T.endVariation x u (finProdFinEquiv (d.succAbove j.divNat, j.modNat)) -
      ∑ i, M i j • e i ∈ (T.problem x u r).sections)
    {v : Fin n → ℂ → Vec} {w : Fin 2 → ℂ → Vec} {B : Matrix (Fin (k * 2)) (Fin n) ℝ}
    {B' : Matrix (Fin (k * 2)) (Fin 2) ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hv : ∀ i, v i - ∑ j, B j i •
      T.endVariation x u (finProdFinEquiv (d.succAbove j.divNat, j.modNat)) ∈
        (T.problem x u r).sections)
    (hw : ∀ l, w l - ∑ j, B' j l •
      T.endVariation x u (finProdFinEquiv (d.succAbove j.divNat, j.modNat)) -
        ∑ m, A m l • T.endVariation x u (finProdFinEquiv (d, m)) ∈ (T.problem x u r).sections)
    {G : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hG : ∀ b, Fin.append v w b = ∑ a, G a b • s a)
    {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : ∀ i, Q i ∈ discForms x) (hQe : ∀ i j, Q i (e j) = 0)
    (hτ : 0 < ((τ : ℤ) : ℝ) * (A.det * G.det * (Matrix.of fun i b => Q i (v b)).det)) :
    let P : DiscProblem := { T.problem x u r with
      unknowns := k * 2
      image := fun j => dbarOperator x (T.potential u) (e j) }
    P.HasEnds top E ∧ P.IsFramedBy Q ∧ P.HasSign top E Q (τ * σ) := by
  intro P
  have hends' : P.HasEnds top E := ⟨hends.1, hends.2, hends.3, hends.4, he0⟩
  obtain ⟨⟨Q₀, hQ₀e, hQ₀, hdet⟩, h⟩ := hσ
  have h := h Q₀ ⟨hQ₀e, hQ₀, hdet⟩
  let ζ : Fin (k * 2) → ℂ → Vec := fun j =>
    T.endVariation x u (finProdFinEquiv (d.succAbove j.divNat, j.modNat))
  let η : Fin 2 → ℂ → Vec := fun l => T.endVariation x u (finProdFinEquiv (d, l))
  let P₁ : DiscProblem := { T.problem x u r with
    unknowns := k * 2 + 2
    image := fun j => dbarOperator x (T.potential u) (Fin.append ζ η j) }
  have hpair (i : Fin (k + 1)) : Even (finProdFinEquiv (i, (0 : Fin 2)) : ℕ) ∧
      (finProdFinEquiv (i, (1 : Fin 2)) : ℕ) = finProdFinEquiv (i, (0 : Fin 2)) + 1 := by
    simp [finProdFinEquiv, add_comm]
  let ρ : Fin (k + 1) ≃ Fin (k + 1) := (finSuccEquiv' (Fin.last k)).trans (finSuccEquiv' d).symm
  have hρ (i : Fin (k + 1)) (l : Fin 2) : Fin.append ζ η (finCongr (Nat.succ_mul k 2)
      (finProdFinEquiv (i, l))) = T.endVariation x u (finProdFinEquiv (ρ i, l)) := by
    induction i using Fin.lastCases with
    | last =>
      have h1 : finCongr (Nat.succ_mul k 2) (finProdFinEquiv (Fin.last k, l)) =
        Fin.natAdd (k * 2) l := Fin.ext (by simp [finProdFinEquiv]; omega)
      simp [h1, η, ρ]
    | cast j =>
      have h1 : finCongr (Nat.succ_mul k 2) (finProdFinEquiv (j.castSucc, l)) =
        Fin.castAdd 2 (finProdFinEquiv (j, l)) := Fin.ext (by simp [finProdFinEquiv])
      obtain ⟨h2, h3⟩ := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (j, l))
      simp [h1, ζ, ρ, h2, h3, finSuccEquiv'_last_apply_castSucc]
  obtain ⟨hQ₁, h₁⟩ : P₁.IsFramedBy Q₀ ∧ P₁.HasSign top E Q₀ σ :=
    DiscProblem.HasSign.of_pairs (P := T.problem x u r) hQ₀ h
      (e := (ρ.prodCongr (Equiv.refl _)).trans finProdFinEquiv)
      (e' := finProdFinEquiv.trans (finCongr (Nat.succ_mul k 2))) (fun i => hpair _) hpair
      fun ⟨i, l⟩ => congrArg (dbarOperator x (T.potential u)) (hρ i l)
  have hlin {m : ℕ} {q : Fin m → (ℂ → Vec) → ℝ} (hq : ∀ i, q i ∈ discForms x) :
      IsLinearMap ℝ fun ξ i => q i ξ :=
    ⟨fun a b => funext fun i => (isLinearMap_discForm (hq i)).map_add a b,
      fun c a => funext fun i => (isLinearMap_discForm (hq i)).map_smul c a⟩
  let U1 : Submodule ℝ (ℂ → Vec) :=
    { carrier := {ξ | ContDiffOn ℝ ∞ ξ (puncturedHalf x)}
      add_mem' := ContDiffOn.add
      zero_mem' := contDiffOn_const
      smul_mem' := fun c _ h => contDiffOn_const.smul h }
  have hD : IsLinearMap ℝ fun ξ : U1 => dbarOperator x (T.potential u) ξ :=
    ⟨fun ξ η => dbarOperator_add ξ.2 η.2, fun c ξ => dbarOperator_smul ξ.2 c⟩
  have hU : discSectionSpace x (T.boundaryFrame u) r ≤ U1 := fun ξ h => h.2.1
  have hD0 (b) : dbarOperator x (T.potential u) (Fin.append v w b) = 0 := by
    rw [hG]
    exact (IsSolution.sum hev (s := Finset.univ) hs _).1
  have hDv (i) : dbarOperator x (T.potential u) (v i) = 0 := by
    simpa using hD0 (Fin.castAdd 2 i)
  have hDw (l) : dbarOperator x (T.potential u) (w l) = 0 := by
    simpa using hD0 (Fin.natAdd n l)
  have hdet₀ : (Matrix.of fun i b => Q₀ i (Fin.append v w b)).det =
      (Matrix.of fun i j => Q₀ i (s j)).det * G.det := by
    rw [← Matrix.det_mul]
    congr 1
    ext i b
    rw [Matrix.of_apply, hG]
    exact (congrFun (IsPositiveFraming.mulVec_eq ⟨hQ₀e, hQ₀, hdet⟩ fun a => G a b) i).symm
  obtain ⟨⟨hA, hG0⟩, hQv⟩ := (mul_ne_zero_iff.1 (right_ne_zero_of_mul hτ.ne')).imp_left
    mul_ne_zero_iff.1
  have hQl := hlin (q := Q₀) hQ₀.2.1
  have hQ' : P.IsFramedBy Q := isFraming_dropUnknowns (T0 := discTargetSpace x) hU hD hes heT
    hM.ne' he (η := η) (fun l => hev _) hv hDv hw hDw hA hQl (fun j => funext fun i => hQ₀e i _)
    (fun j => funext fun i => hQ₀e i _) (hdet₀ ▸ mul_ne_zero hdet.ne' hG0) (hlin hQ)
    (fun j => funext fun i => hQe i j) hQ hQv hQ₁
  have key := relSign_dropUnknowns (T0 := discTargetSpace x) (Q0 := discForms x) hU hD
    (Submodule.zero_mem _) hes he (η := η) (fun l => hev _) hv hDv hw hDw hA hQl
    (fun j => funext fun i => hQ₀e i _) (fun j => funext fun i => hQ₀e i _) (hlin hQ)
    (fun j => funext fun i => hQe i j) hQ₁ hQ'
  rw [hdet₀, sign_pos hM, sign_mul, sign_pos hdet] at key
  obtain ⟨i', hP₁⟩ := hP.exists_of_image hQ₁.1
  have hends₁ : P₁.HasEnds top E := ⟨hends.1, hends.2, hends.3, hends.4, by
    obtain ⟨δ, hδ, h0⟩ := hends.image_eq_zero
    refine ⟨δ, hδ, fun j => ?_⟩
    change Fin (k * 2 + 2) at j
    induction j using Fin.addCases with
    | left j =>
      simpa [P₁, ζ, problem] using h0 (finProdFinEquiv (d.succAbove j.divNat, j.modNat))
    | right l => simpa [P₁, η, problem] using h0 (finProdFinEquiv (d, l))⟩
  refine ⟨hends', hQ', DiscProblem.HasSign.mul_relSign (P := P₁) (r := r') hP₁ htop hE hends₁ hQ₁
    ((even_two.mul_left k).add even_two) (even_two.mul_left k) h₁ hends' hQ' ?_⟩
  have h2 : (SignType.sign (A.det * G.det * (Matrix.of fun i b => Q i (v b)).det) : ℤ) = τ := by
    rcases Int.units_eq_one_or τ with rfl | rfl
    · rw [sign_pos (by simpa using hτ)]
      rfl
    · rw [sign_neg (by simpa using hτ)]
      rfl
  have h3 : (SignType.sign A.det : ℤ) * (SignType.sign (Matrix.of fun i b => Q i (v b)).det : ℤ) *
      ((SignType.sign A.det : ℤ) * (SignType.sign (Matrix.of fun i b => Q i (v b)).det : ℤ)) =
        1 := by
    rw [← SignType.coe_mul, ← sign_mul, ← SignType.coe_mul, ← sign_mul,
      sign_pos (mul_self_pos.2 (mul_ne_zero hA hQv))]
    rfl
  refine (relSign_comm (T0 := discTargetSpace x) P₁.isLinearMap_operator).trans ?_
  refine (mul_one _).symm.trans ?_
  rw [← h3, ← mul_assoc, ← h2]
  refine (congrArg (· * _) key).trans ?_
  rw [SignType.coe_one, one_mul, one_mul, sign_mul, sign_mul, SignType.coe_mul, SignType.coe_mul]
  ring

end FramedTarget

end KnotContact

end
