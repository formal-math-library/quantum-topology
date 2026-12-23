/-
The hat complex of a grid diagram of a knot under quasi-isomorphisms and grid moves.
-/
import Canon.Lemmas.Grid.FilteredMoves
import Canon.Lemmas.Grid.HatTauUnknot
import Canon.Lemmas.Grid.LabelledMoves
import Canon.Lemmas.Grid.MoveInvariantGlue
import Canon.Lemmas.Grid.StabilizationSlide
import Canon.Lemmas.Homology.ConeTransfer

/-!
# The classes of `Ĉ(G)` under grid moves

The homology of `Ĉ(G) = C⁻(G) / U C⁻(G)` with its levels is that of the cone of `U` on `C⁻(G)`, so
it is carried by the filtered quasi-isomorphisms of the invariance theorem for `C⁻`.

* `Grid.Diagram.HasUniqueHatClass`: any two cycles of `Ĉ(G)` that do not bound are homologous.
* `Grid.Diagram.hat_iff_of_lMoveEquiv`: both are unchanged by grid moves of knots.
-/

namespace Grid

namespace Diagram

variable {n n' : ℕ}

/-- Any two chains that are cycles and not boundaries modulo `U_i` differ by a boundary modulo
`U_i`. -/
def HasUniqueHatClass (G : Diagram n) (i : Fin n) : Prop :=
  ∀ ⦃c c' f f' : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)⦄,
    G.differential (ZMod 2) (fun _ => 1) c =
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f →
    G.differential (ZMod 2) (fun _ => 1) c' =
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f' →
    (∀ e g, c - G.differential (ZMod 2) (fun _ => 1) e ≠
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • g) →
    (∀ e g, c' - G.differential (ZMod 2) (fun _ => 1) e ≠
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • g) →
    ∃ e g, c - c' - G.differential (ZMod 2) (fun _ => 1) e =
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • g

/-- The differential of the grid complex, as an additive map. -/
private noncomputable def diffHom (G : Diagram n) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom

/-- The variable of a column, as an additive map. -/
private noncomputable def varHom (i : Fin n) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  DistribSMul.toAddMonoidHom _ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))

private theorem diff_sq (G : Diagram n) (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.differential (ZMod 2) (fun _ => 1) (G.differential (ZMod 2) (fun _ => 1) z) = 0 :=
  LinearMap.congr_fun
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl fun _ => 1) z

/-- If `∂c` is a multiple of `U_i`, the multiplier is a cycle. -/
private theorem diff_eq_zero_of_eq_smul (G : Diagram n) {i : Fin n}
    {c f : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (h : G.differential (ZMod 2) (fun _ => 1) c =
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f) :
    G.differential (ZMod 2) (fun _ => 1) f = 0 :=
  eq_zero_of_X_smul_eq_zero (ZMod 2) i (by rw [← map_smul, ← h, diff_sq])

private theorem isBoundary_iff (G : Diagram n) {i : Fin n}
    {a b : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (h : diffHom G a + varHom i b = 0) :
    HomologyCone.IsBoundary (diffHom G) (varHom i) a b ↔
      ∃ e g, a - G.differential (ZMod 2) (fun _ => 1) e =
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • g := by
  refine Iff.intro (fun ⟨p, q, hp, _⟩ => ⟨p, q, ?_⟩) fun ⟨e, g, he⟩ => ⟨e, g, ?_, ?_⟩
  · exact sub_eq_of_eq_add' hp.symm
  · exact (sub_eq_iff_eq_add'.1 he).symm
  · -- the second part is forced, as `U_i` is injective
    have h' : G.differential (ZMod 2) (fun _ => 1) a +
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • b = 0 := h
    rw [sub_eq_iff_eq_add'.1 he, map_add, diff_sq, zero_add, map_smul, ← smul_add] at h'
    exact neg_eq_of_add_eq_zero_right (eq_zero_of_X_smul_eq_zero (ZMod 2) i h')

private theorem atMostOneClass_iff (G : Diagram n) (i : Fin n) :
    HomologyCone.AtMostOneClass (diffHom G) (varHom i) ↔ G.HasUniqueHatClass i := by
  constructor
  · intro H c c' f f' hc hc' hne hne'
    have h : ∀ {c f}, G.differential (ZMod 2) (fun _ => 1) c =
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f →
        diffHom G c + varHom i (-f) = 0 := fun {c f} hc => by
      change _ + (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • -f = 0
      rw [smul_neg, add_neg_eq_zero]
      exact hc
    have h0 : ∀ {c f}, G.differential (ZMod 2) (fun _ => 1) c =
        (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f → diffHom G (-f) = 0 :=
      fun hc => by rw [map_neg, neg_eq_zero]; exact G.diff_eq_zero_of_eq_smul hc
    refine (G.isBoundary_iff (i := i) (b := -f - -f') ?_).1
      (H (h hc) (h0 hc) (h hc') (h0 hc')
        (fun hB => let ⟨e, g, he⟩ := (G.isBoundary_iff (h hc)).1 hB; hne e g he)
        fun hB => let ⟨e, g, he⟩ := (G.isBoundary_iff (h hc')).1 hB; hne' e g he)
    rw [map_sub, map_sub, sub_add_sub_comm, h hc, h hc', sub_zero]
  · intro H a b a' b' hab hb hab' hb' hne hne'
    refine (G.isBoundary_iff ?_).2 (H (f := -b) (f' := -b') ?_ ?_
      (fun e g he => hne ((G.isBoundary_iff hab).2 ⟨e, g, he⟩))
      fun e g he => hne' ((G.isBoundary_iff hab').2 ⟨e, g, he⟩))
    · rw [map_sub, map_sub, sub_add_sub_comm, hab, hab', sub_zero]
    · rw [smul_neg]
      exact eq_neg_of_add_eq_zero_left hab
    · rw [smul_neg]
      exact eq_neg_of_add_eq_zero_left hab'

private theorem const_sub_single (G : Diagram n) (hG : ∀ j j', G.comp j = G.comp j') (i : Fin n)
    (k : ℤ) : (fun _ : G.Component => ((k + 1 : ℤ) : ℚ)) - Pi.single (G.comp i) 1 =
      fun _ => (k : ℚ) := by
  funext c
  obtain ⟨j, rfl⟩ := G.comp_surjective c
  rw [Pi.sub_apply, hG j i, Pi.single_eq_same]
  push_cast
  ring

private theorem hasClass_iff (G : Diagram n) (hG : ∀ j j', G.comp j = G.comp j') (i : Fin n)
    (k : ℤ) :
    HomologyCone.HasClass (diffHom G) (varHom i)
        (G.alexanderFiltration (ZMod 2) fun _ => (k : ℚ)).toAddSubgroup
        (G.alexanderFiltration (ZMod 2) fun _ => ((k + 1 : ℤ) : ℚ)).toAddSubgroup ↔
      G.HasHatCycle i k := by
  constructor
  · rintro ⟨a, ha, b, -, hab, hb, hne⟩
    refine ⟨a, ha, ⟨-b, ?_⟩, fun e g he => hne ((G.isBoundary_iff hab).2 ⟨e, g, he⟩)⟩
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_left hab
  · rintro ⟨c, hc, ⟨f, hf⟩, hne⟩
    have h : diffHom G c + varHom i (-f) = 0 := by
      change _ + (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • -f = 0
      rw [smul_neg, add_neg_eq_zero]
      exact hf
    refine ⟨c, hc, -f, neg_mem ?_, h, ?_,
      fun hB => let ⟨e, g, he⟩ := (G.isBoundary_iff h).1 hB; hne e g he⟩
    · have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • f ∈
          G.alexanderFiltration (ZMod 2) (fun _ => (k : ℚ)) := by
        rw [← hf]
        exact G.differential_mem_alexanderFiltration (ZMod 2) _ hc
      have h2 := G.mem_alexanderFiltration_of_X_smul_mem (ZMod 2) i h1
      rw [← G.const_sub_single hG i k, sub_add_cancel] at h2
      exact h2
    · rw [map_neg, neg_eq_zero]
      exact G.diff_eq_zero_of_eq_smul hf

section Transfer

variable {C : Type} [AddCommGroup C] [Module (MvPolynomial (Fin 1) (ZMod 2)) C]

/-- The variable of the middle complex of a quasi-isomorphism, as an additive map. -/
private noncomputable def midVar : C →+ C :=
  DistribSMul.toAddMonoidHom C (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))

private theorem midVar_mem_level {gradeC : ℤ → AddSubgroup C}
    {levelC : (Fin 1 → ℚ) → Submodule (MvPolynomial (Fin 1) (ZMod 2)) C}
    {dC : C →ₗ[MvPolynomial (Fin 1) (ZMod 2)] C}
    (hC : IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) gradeC levelC dC) (k : ℤ) :
    ∀ c ∈ (levelC fun _ => ((k + 1 : ℤ) : ℚ)).toAddSubgroup,
      midVar c ∈ (levelC fun _ => (k : ℚ)).toAddSubgroup := by
  intro c hc
  have h1 := hC.X_smul_mem_level 0 _ c hc
  have h2 : (fun _ : Fin 1 => ((k + 1 : ℤ) : ℚ)) - Pi.single (0 : Fin 1) (1 : ℚ) =
      fun _ => (k : ℚ) := by
    funext i
    rw [Subsingleton.elim i 0, Pi.sub_apply, Pi.single_eq_same]
    push_cast
    ring
  rw [h2] at h1
  exact h1

/-- A filtered quasi-isomorphism onto the grid complex of a knot identifies the classes of `Ĉ`
with the classes of the cone of the variable. -/
private theorem middle_iff {gradeC : ℤ → AddSubgroup C}
    {levelC : (Fin 1 → ℚ) → Submodule (MvPolynomial (Fin 1) (ZMod 2)) C}
    {dC : C →ₗ[MvPolynomial (Fin 1) (ZMod 2)] C}
    (hC : IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) gradeC levelC dC)
    {D : Diagram n} {f : D.Component ≃ Fin 1} {w : Fin 1 → Fin n}
    {χ : C →ₛₗ[(MvPolynomial.rename w : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin n) (ZMod 2)).toRingHom]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))}
    {gradeD : ℤ → AddSubgroup (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))}
    (hχ : IsFilteredQuasiIso gradeC levelC dC gradeD
      (fun s : Fin 1 → ℚ => D.alexanderFiltration (ZMod 2) fun c => s (f c))
      (D.differential (ZMod 2) fun _ => 1) χ) :
    (∀ k : ℤ, HomologyCone.HasClass dC.toAddMonoidHom midVar
        (levelC fun _ => (k : ℚ)).toAddSubgroup
        (levelC fun _ => ((k + 1 : ℤ) : ℚ)).toAddSubgroup ↔ D.HasHatCycle (w 0) k) ∧
      (HomologyCone.AtMostOneClass dC.toAddMonoidHom midVar ↔ D.HasUniqueHatClass (w 0)) := by
  have hD : ∀ j j', D.comp j = D.comp j' := fun j j' => f.injective (Subsingleton.elim _ _)
  obtain ⟨-, hlev, hd, hbij⟩ := hχ
  beta_reduce at hlev hbij
  obtain ⟨sC, hsC⟩ := hC.exists_level_eq_top
  obtain ⟨sD, hsD⟩ := (D.isFilteredComplex_labelled f
    (isSignFunction_of_two_eq_zero (rfl : (2 : ZMod 2) = 0) fun _ => 1)).exists_level_eq_top
  have htC := hsC (sC ⊔ sD) le_sup_left
  have htD := hsD (sC ⊔ sD) le_sup_right
  have hq : HomologyCone.IsQuasiIso dC.toAddMonoidHom midVar (diffHom D) (varHom (w 0))
      χ.toAddMonoidHom := by
    refine ⟨hd, fun c => ?_, fun a => map_smul (D.differential (ZMod 2) fun _ => 1) _ a,
      fun c => map_smul dC _ c, fun _ _ => trivial, fun c _ hdc => ?_, fun a _ hda => ?_⟩
    · change χ ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • c) =
        (MvPolynomial.X (w 0) : MvPolynomial (Fin n) (ZMod 2)) • χ c
      rw [map_smulₛₗ]
      congr 1
      exact MvPolynomial.rename_X w 0
    · rintro ⟨a, -, ha⟩
      obtain ⟨c', -, hc'⟩ := (hbij (sC ⊔ sD)).1 c (by rw [htC]; trivial) hdc
        ⟨a, htD.symm ▸ Submodule.mem_top (x := a), ha⟩
      exact ⟨c', trivial, hc'⟩
    · obtain ⟨c, -, hdc, b, -, hb⟩ :=
        (hbij (sC ⊔ sD)).2 a (htD.symm ▸ Submodule.mem_top (x := a)) hda
      exact ⟨c, trivial, hdc, b, trivial, hb⟩
  have hb : ∀ q : ℚ, HomologyCone.BijOn dC.toAddMonoidHom (diffHom D) χ.toAddMonoidHom
      (levelC fun _ => q).toAddSubgroup
      (D.alexanderFiltration (ZMod 2) fun _ => q).toAddSubgroup :=
    fun q => ⟨hlev fun _ => q, hbij fun _ => q⟩
  refine ⟨fun k => ?_, hq.atMostOneClass_iff.trans (D.atMostOneClass_iff _)⟩
  refine (hq.hasClass_iff (hb k) (hb ((k + 1 : ℤ) : ℚ)) (midVar_mem_level hC k)
    fun a ha => ?_).trans (D.hasClass_iff hD (w 0) k)
  have h1 := D.X_smul_mem_alexanderFiltration (ZMod 2) (w 0) ha
  rw [D.const_sub_single hD] at h1
  exact h1

end Transfer

/-- Diagrams of knots with quasi-isomorphic grid complexes have hat classes in the same levels,
and a unique class both or neither. -/
theorem FilteredEquiv.hat_iff {G : Diagram n} {G' : Diagram n'} {m : Fin 1 → Fin n}
    {m' : Fin 1 → Fin n'} {e : G.Component ≃ Fin 1} {e' : G'.Component ≃ Fin 1}
    (h : G.FilteredEquiv (ZMod 2) G' m m' e e' (fun _ => 1) (fun _ => 1)) :
    (∀ k : ℤ, G.HasHatCycle (m 0) k ↔ G'.HasHatCycle (m' 0) k) ∧
      (G.HasUniqueHatClass (m 0) ↔ G'.HasUniqueHatClass (m' 0)) := by
  obtain ⟨C, i1, i2, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  obtain ⟨hk, hu⟩ := middle_iff hC hφ
  obtain ⟨hk', hu'⟩ := middle_iff hC hψ
  exact ⟨fun k => (hk k).symm.trans (hk' k), hu.symm.trans hu'⟩

/-- A grid diagram whose columns lie on one component has its components numbered by one
number. -/
noncomputable def componentEquivFinOne (G : Diagram n) (i : Fin n)
    (hG : ∀ j j', G.comp j = G.comp j') : G.Component ≃ Fin 1 where
  toFun _ := 0
  invFun _ := G.comp i
  left_inv c := by
    obtain ⟨j, rfl⟩ := G.comp_surjective c
    exact hG i j
  right_inv _ := Subsingleton.elim _ _

/-- **The classes of `Ĉ` are unchanged by moves of knots.** -/
theorem hat_iff_of_lMoveEquiv {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin 1}
    {lab' : Fin n' → Fin 1} (h : G.LMoveEquiv lab G' lab') (hG : ∀ j j', G.comp j = G.comp j')
    (hG' : ∀ j j', G'.comp j = G'.comp j') (i : Fin n) (i' : Fin n') :
    (∀ k : ℤ, G.HasHatCycle i k ↔ G'.HasHatCycle i' k) ∧
      (G.HasUniqueHatClass i ↔ G'.HasUniqueHatClass i') :=
  ((isMoveInvariant_filteredEquiv (ZMod 2)).of_lMoveEquiv h (G.componentEquivFinOne i hG)
    (fun _ => Subsingleton.elim _ _) (G'.componentEquivFinOne i' hG')
    (fun _ => Subsingleton.elim _ _) (fun _ => i) (fun _ => Subsingleton.elim _ _) (fun _ => i')
    (fun _ => Subsingleton.elim _ _) (isSignFunction_of_two_eq_zero rfl fun _ => 1)
    (isSignFunction_of_two_eq_zero rfl fun _ => 1)).hat_iff

/-- A move between diagrams whose columns carry one label is a sequence of labelled moves. -/
theorem Move.lMoveEquiv {G : Diagram n} {G' : Diagram n'} (h : Move G G') :
    G.LMoveEquiv (fun _ => (0 : Fin 1)) G' fun _ => 0 := by
  have hS : ∀ {p : ℕ} {A : Diagram p} {B : Diagram p.succ}, A.IsStabilization B →
      A.LMoveEquiv (fun _ => (0 : Fin 1)) B fun _ => 0 := by
    intro p A B h
    obtain ⟨B', hB', hchain⟩ := h.exists_isStabilizationX
    obtain ⟨j, q, rO, rX, hr, ⟨c, hc, hq⟩, hO, hX, hOp, hXp⟩ := hB'
    refine LMoveEquiv.trans (LMoveEquiv.of_stabilization (G' := B') (lab' := fun _ => 0)
      ⟨j, q, rO, rX, hr, ⟨c, Or.inr hc, hq⟩, hO, hX, hOp, hXp, fun _ => rfl, rfl⟩) ?_
    clear hr hc hq hO hX hOp hXp h
    induction hchain with
    | refl => exact LMoveEquiv.refl _ _
    | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep with h1 | ⟨a, b, hO, hX⟩
      · rcases isCommutation_iff.2 (Or.inl h1) with
          ⟨i, j, h1, h2, h3, h4, h5⟩ | ⟨i, j, h1, h2, h3, h4, h5⟩
        · exact .of_commutation (Or.inl ⟨i, j, h1, h2, h3, h4, h5, fun _ => rfl⟩)
        · exact .of_commutation (Or.inr ⟨i, j, h1, h2, h3, h4, h5, rfl⟩)
      · exact .of_cyclicPermutation ⟨a, b, hO, hX, fun _ => rfl⟩
  cases h with
  | cyclicPermutation h =>
    obtain ⟨a, b, hO, hX⟩ := h
    exact .of_cyclicPermutation ⟨a, b, hO, hX, fun _ => rfl⟩
  | commutation h =>
    rcases h with ⟨i, j, h1, h2, h3, h4, h5⟩ | ⟨i, j, h1, h2, h3, h4, h5⟩
    · exact .of_commutation (Or.inl ⟨i, j, h1, h2, h3, h4, h5, fun _ => rfl⟩)
    · exact .of_commutation (Or.inr ⟨i, j, h1, h2, h3, h4, h5, rfl⟩)
  | stabilization h => exact hS h
  | destabilization h => exact (hS h).symm

/-- Two cycles of `Ĉ` of the diagram `Grid.Diagram.unknotTwo` that do not bound are homologous. -/
theorem unknotTwo_hasUniqueHatClass (i : Fin 2) : unknotTwo.HasUniqueHatClass i := by
  -- a cycle bounds as soon as the transposition has no constant coefficient in it
  have key : ∀ c f, unknotTwo.differential (ZMod 2) (fun _ => 1) c =
      (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) • f →
      MvPolynomial.constantCoeff (c (Equiv.swap 0 1)) = 0 →
      ∃ e g, c - unknotTwo.differential (ZMod 2) (fun _ => 1) e =
        (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) • g := by
    intro c f hc h0
    obtain ⟨a, ha⟩ : (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) ∣ c 1 := by
      have h := X_dvd_apply_of_eq_X_smul hc (Equiv.swap 0 1)
      rw [unknotTwo_differential_apply_swap, MvPolynomial.X_dvd_mul_iff] at h
      exact h.resolve_left (not_X_dvd_X_zero_add_X_one i)
    have hmem : c (Equiv.swap 0 1) ∈
        Ideal.span {MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X i} := by
      rw [← MvPolynomial.support_sum_monomial_coeff (c (Equiv.swap 0 1))]
      refine Ideal.sum_mem _ fun m hm => ?_
      have hm1 : 1 ≤ m 0 + m 1 := by
        by_contra hlt
        have hm0 : m = 0 := by
          ext j
          fin_cases j <;> simp <;> omega
        rw [MvPolynomial.mem_support_iff, hm0] at hm
        exact hm h0
      obtain ⟨q, q', hq⟩ := exists_monomial_eq_add i m hm1
      refine Ideal.mem_span_pair.2 ⟨MvPolynomial.C (MvPolynomial.coeff m (c (Equiv.swap 0 1))) * q,
        MvPolynomial.C (MvPolynomial.coeff m (c (Equiv.swap 0 1))) * q', ?_⟩
      have hC : MvPolynomial.monomial m (MvPolynomial.coeff m (c (Equiv.swap 0 1))) =
          MvPolynomial.C (MvPolynomial.coeff m (c (Equiv.swap 0 1))) *
            MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hC, hq]
      ring
    obtain ⟨q, q', hq⟩ := Ideal.mem_span_pair.1 hmem
    refine ⟨Finsupp.single 1 q, Finsupp.single 1 a + Finsupp.single (Equiv.swap 0 1) q', ?_⟩
    ext x : 1
    rw [unknotTwo_differential_single_one, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.add_apply]
    rcases perm_fin_two x with rfl | rfl
    · rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide), sub_zero, add_zero, smul_eq_mul, ha]
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same,
        zero_add, smul_eq_mul, ← hq]
      ring
  intro c c' f f' hc hc' hne hne'
  have h1 : ∀ {c f}, unknotTwo.differential (ZMod 2) (fun _ => 1) c =
      (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) • f →
      (∀ e g, c - unknotTwo.differential (ZMod 2) (fun _ => 1) e ≠
        (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) • g) →
      MvPolynomial.constantCoeff (c (Equiv.swap 0 1)) = 1 := fun {c f} hc hne =>
    ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_left fun h0 =>
      let ⟨e, g, he⟩ := key c f hc h0
      hne e g he
  refine key (c - c') (f - f') (by rw [map_sub, hc, hc', smul_sub]) ?_
  rw [Finsupp.sub_apply, map_sub, h1 hc hne, h1 hc' hne', sub_self]

end Diagram

end Grid
