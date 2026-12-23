/-
Two strings on one visit at a splitting vertex fuse.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingPairing
import Canon.Lemmas.FusionTheory.WalkerWang.VisitLabels

/-!
# Two strings on one visit at a splitting vertex

Two ends on one leg, a standing one and a moving one, are expanded in states with one fused end.
When the two walks one after the other are, behind a fused end, the walk of the fused end, the
product of the two matrices is the matrix of the fused string between the two expansions.

## Main definitions

* `FusionTheory.SplittingVertex.Fused`: a channel of two ends and a state with one end.
* `FusionTheory.SplittingVertex.fusedVec`: its morphism.

## Main results

* `FusionTheory.SplittingVertex.pairMatrix_eq_sum_fused`: the product in the channels.
* `FusionTheory.SplittingVertex.exists_double_of_tree`: two ends on one leg with the labels of a
  fused end.
* `FusionTheory.SplittingVertex.sum_matrix_mul_matrix_eq_fused`: the product of two matrices of one
  walk as the matrices of the fused ends between two gauges.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

namespace SplittingVertex

variable (T) in
/-- A channel of the ends `t` and `s` and a state with an end of the channel on a leg. -/
abbrev Fused (t s : M) (d : Leg) (F : Frame M) : Type u :=
  Σ w : M, T.V t s w × Tree T w (d, true) (F .root) (F .fst) (F .snd)

/-- The morphism of a fused end: the end split into two and carried on by `ψ`. -/
noncomputable def fusedVec {t s : M} {d : Leg} {F : Frame M} {X : T.Obj}
    (ψ : insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
      (gap (d, true)) ⟶ X) (l : Fused T t s d F) : simpleObj T (F .root) ⟶ X :=
  vec l.2.2 ≫ insMap (splitting l.2.1) [simpleObj T (F .fst), simpleObj T (F .snd)]
    (gap (d, true)) ≫ ψ

/-- Multiples of the identity of a simple object have equal factors when they are equal. -/
theorem eq_of_smul_id_eq {u : M} {c c' : ℂ}
    (h : c • 𝟙 (simpleObj T u) = c' • 𝟙 (simpleObj T u)) : c = c' := by
  have h' := congrFun (congrFun (congrFun h u) (gen T u)) (gen T u)
  simpa [Matrix.one_apply] using h'

variable (B : T.Braiding)

/-- Two walks one after the other along the walk of their fused end: their matrix is the matrix of
the fused end between the two expansions. -/
theorem pairMatrix_eq_sum_fused {s t : M} {F : Frame M} {a z : Leg} (h : z ≠ a)
    (v : Walk (a, true) (z, true))
    (e₂ : standWord T s t F (standSlot a (gap (a, true))) ≅
      standWord T s t F (standSlot a (gap (z, true))))
    (he : ∀ {e : M} (j : StandJunction T s a e F)
      (f : simpleObj T (F.set a e .root) ⟶ frameWord T (simpleObj T t) (F.set a e) (gap (a, true))),
      stand a j f ≫ e₂.hom =
        stand a j (f ≫ (v.hom B (simpleObj T t) (F.set a e .fst) (F.set a e .snd)).hom))
    (e₂' : standWord T t s F (standSlot z (gap (a, true))) ≅
      standWord T t s F (standSlot z (gap (z, true))))
    (he' : ∀ {e : M} (j : StandJunction T t z e F)
      (f : simpleObj T (F.set z e .root) ⟶ frameWord T (simpleObj T s) (F.set z e) (gap (a, true))),
      stand z j f ≫ e₂'.hom =
        stand z j (f ≫ (v.hom B (simpleObj T s) (F.set z e .fst) (F.set z e .snd)).hom))
    (ψ : insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
      (gap (a, true)) ⟶ standWord T s t F (standSlot a (gap (a, true))))
    (ψ' : insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
      (gap (z, true)) ⟶ standWord T t s F (standSlot z (gap (z, true))))
    (A : Double T s t a a F → Fused T t s a F → ℂ)
    (A' : Double T t s z z F → Fused T t s z F → ℂ)
    (ha : ∀ D, doubleVec D = ∑ l, A D l • fusedVec ψ l)
    (hz : ∀ D' l', fusedVec ψ' l' ≫ adjointHom (doubleVec D') =
      star (A' D' l') • 𝟙 (simpleObj T (F .root)))
    (hcore : ∀ (w : M) (al : T.V t s w), (v.phase B t * v.phase B s) •
        (insMap (splitting al) _ (gap (a, true)) ≫ ψ ≫ e₂.hom ≫ (regroupIso s t F h).hom ≫
          e₂'.hom) =
      v.phase B w • ((v.hom B (simpleObj T w) (F .fst) (F .snd)).hom ≫
        insMap (splitting al) _ (gap (z, true)) ≫ ψ'))
    (D : Double T s t a a F) (D' : Double T t s z z F) :
    pairMatrix B h v v D D' = ∑ l, ∑ x', A D l *
      v.coeff B l.1 (F .root) (F .fst) (F .snd) l.2.2 x' * star (A' D' ⟨l.1, l.2.1, x'⟩) := by
  have h1 := phase_smul_doubleVec_comp_pair B h v v e₂ he e₂' he' D
  have h2 : (v.phase B t * v.phase B s) •
      (doubleVec D ≫ e₂.hom ≫ (regroupIso s t F h).hom ≫ e₂'.hom) =
      ∑ l, A D l • ∑ x', v.coeff B l.1 (F .root) (F .fst) (F .snd) l.2.2 x' •
        fusedVec ψ' ⟨l.1, l.2.1, x'⟩ := by
    rw [ha, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Linear.smul_comp, smul_comm]
    refine congrArg (A D l • ·) ?_
    have h3 : (v.phase B t * v.phase B s) •
        (fusedVec ψ l ≫ e₂.hom ≫ (regroupIso s t F h).hom ≫ e₂'.hom) =
        (v.phase B l.1 • (vec l.2.2 ≫ (v.hom B (simpleObj T l.1) (F .fst) (F .snd)).hom)) ≫
          insMap (splitting l.2.1) _ (gap (z, true)) ≫ ψ' := by
      simp only [fusedVec, Category.assoc, Linear.smul_comp]
      rw [← Linear.comp_smul, hcore, Linear.comp_smul]
    rw [h3, v.phase_smul_vec_comp B, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun x' _ => Linear.smul_comp _ _ _ _ _ _
  have h4 := congrArg (· ≫ adjointHom (doubleVec D')) (h1.symm.trans h2)
  simp only [Preadditive.sum_comp, Linear.smul_comp, doubleVec_comp_adjointHom, hz, smul_smul,
    ← Finset.sum_smul, Finset.smul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h4
  refine (eq_of_smul_id_eq h4).trans ?_
  simp only [mul_assoc]

/-- The label of a leg inside a junction on it. -/
def innerOf : Leg → (Σ a b c, T.V a b c) → M
  | .root, j => j.2.1
  | .fst, j => j.2.2.1
  | .snd, j => j.2.2.1

/-- The label of a leg outside a junction on it. -/
def outerOf : Leg → (Σ a b c, T.V a b c) → M
  | .root, j => j.2.2.1
  | .fst, j => j.2.1
  | .snd, j => j.2.1

/-- Two junctions that continue the labels of a fused end are two ends on its leg. -/
theorem exists_double_of_tree {s t w : M} : ∀ {d : Leg} {u a b : M} (x : Tree T w (d, true) u a b)
    (jS jM : Σ a b c, T.V a b c), jS.1 = s → jM.1 = t → innerOf d jS = outerOf d jM →
    outerOf d x.junction = outerOf d jS → innerOf d x.junction = innerOf d jM →
    ∃ D : Double T s t d d (mkFrame u a b),
      D.2.2.state = x.state ∧ D.2.2.junction = jM ∧ D.2.1.toSigma = jS
  | .root, u, a, b, ⟨d, _, i⟩, ⟨_, e, U, j⟩, ⟨_, e', _, k⟩, rfl, rfl, h₁, h₂, h₃ => by
    simp only [innerOf, outerOf, Tree.junction] at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact ⟨⟨_, j, _, k, i⟩, rfl, rfl, rfl⟩
  | .fst, u, a, b, ⟨d, _, i⟩, ⟨_, A, e, j⟩, ⟨_, e', _, k⟩, rfl, rfl, h₁, h₂, h₃ => by
    simp only [innerOf, outerOf, Tree.junction] at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact ⟨⟨_, j, _, k, i⟩, rfl, rfl, rfl⟩
  | .snd, u, a, b, ⟨d, _, i⟩, ⟨_, A, e, j⟩, ⟨_, e', _, k⟩, rfl, rfl, h₁, h₂, h₃ => by
    simp only [innerOf, outerOf, Tree.junction] at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact ⟨⟨_, j, _, k, i⟩, rfl, rfl, rfl⟩

/-- A fused end with the state and the outer label of two ends on its leg has their frame. -/
theorem frame_eq_of_tree {s t w : M} {F : Frame M} : ∀ {d : Leg} {u a b : M}
    (D : Double T s t d d F) (x : Tree T w (d, true) u a b), x.state = D.2.2.state →
    outerOf d x.junction = outerOf d D.2.1.toSigma → u = F .root ∧ a = F .fst ∧ b = F .snd
  | .root, _, _, _, ⟨e, j, d, k, i⟩, ⟨d', _, i'⟩, h, h' => by
    simp only [Tree.state, Tree.junction, outerOf, StandJunction.toSigma] at h h'
    cases h
    exact ⟨h', rfl, rfl⟩
  | .fst, _, _, _, ⟨e, j, d, k, i⟩, ⟨d', _, i'⟩, h, h' => by
    simp only [Tree.state, Tree.junction, outerOf, StandJunction.toSigma] at h h'
    cases h
    exact ⟨rfl, h', rfl⟩
  | .snd, _, _, _, ⟨e, j, d, k, i⟩, ⟨d', _, i'⟩, h, h' => by
    simp only [Tree.state, Tree.junction, outerOf, StandJunction.toSigma] at h h'
    cases h
    exact ⟨rfl, rfl, h'⟩

/-- The product of two matrices of one walk, from the fused ends between two gauges that keep
the labels. -/
theorem sum_matrix_mul_matrix_eq_fused {s t : M} {a z : Leg} (h : z ≠ a)
    (v : Walk (a, true) (z, true))
    (g g' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ w, T.V t s w) × (Σ a b c, T.V a b c) → ℂ)
    (hg : ∀ jk il, g jk il ≠ 0 → jk.1.1 = s ∧ jk.2.1 = t ∧ innerOf a jk.1 = outerOf a jk.2 ∧
      outerOf a il.2 = outerOf a jk.1 ∧ innerOf a il.2 = innerOf a jk.2)
    (hg' : ∀ jk il, g' jk il ≠ 0 → jk.1.1 = s ∧ jk.2.1 = t ∧ innerOf z jk.2 = outerOf z jk.1 ∧
      outerOf z il.2 = outerOf z jk.2 ∧ innerOf z il.2 = innerOf z jk.1)
    (H : ∀ (F : Frame M) (D : Double T s t a a F) (D' : Double T t s z z F),
      pairMatrix B h v v D D' = ∑ l : Fused T t s a F, ∑ x',
        (if l.2.2.state = D.2.2.state then
          g (D.2.1.toSigma, D.2.2.junction) (⟨l.1, l.2.1⟩, l.2.2.junction) else 0) *
        v.coeff B l.1 (F .root) (F .fst) (F .snd) l.2.2 x' *
        star (if x'.state = D'.2.2.state then
          g' (D'.2.2.junction, D'.2.1.toSigma) (⟨l.1, l.2.1⟩, x'.junction) else 0))
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', v.matrix B s (y'', j') (y', j) * v.matrix B t (y', k') (y, k) =
      ∑ i : Σ w, T.V t s w, ∑ l', ∑ l,
        star (g' (j', k') (i, l')) * g (j, k) (i, l) * v.matrix B i.1 (y'', l') (y, l) := by
  classical
  let G : (Σ w, T.V t s w) → M → M → M → ℂ := fun i u p q =>
    ∑ x : Tree T i.1 (a, true) u p q, ∑ x' : Tree T i.1 (z, true) u p q,
      (if x.state = y then g (j, k) (i, x.junction) else 0) * v.coeff B i.1 u p q x x' *
        star (if x'.state = y'' then g' (j', k') (i, x'.junction) else 0)
  have hR : ∑ i : Σ w, T.V t s w, ∑ l', ∑ l,
      star (g' (j', k') (i, l')) * g (j, k) (i, l) * v.matrix B i.1 (y'', l') (y, l) =
      ∑ i, ∑ u, ∑ p, ∑ q, G i u p q := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Walk.matrix, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun l' _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_congr rfl fun l' _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl fun l' _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_congr rfl fun l' _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl fun l' _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [mul_ite, mul_zero, Prod.mk.injEq, ite_and, apply_ite star, star_zero, ite_mul,
      zero_mul]
    split_ifs <;> simp [*, mul_comm, mul_assoc]
  rw [hR]
  by_cases hex : ∃ F, ∃ D : Double T s t a a F, ∃ D' : Double T t s z z F,
      D.2.2.state = y ∧ D.2.2.junction = k ∧ D.2.1.toSigma = j ∧
        D'.2.2.state = y'' ∧ D'.2.2.junction = j' ∧ D'.2.1.toSigma = k'
  · obtain ⟨F, D, D', rfl, rfl, rfl, rfl, rfl, rfl⟩ := hex
    rw [← pairMatrix_eq_sum_matrix B h v v D D', H F D D']
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun al _ => ?_
    refine Eq.trans ?_ (Finset.sum_eq_single (F .root) ?_ (by simp)).symm
    · refine Eq.trans ?_ (Finset.sum_eq_single (F .fst) ?_ (by simp)).symm
      · refine Eq.trans ?_ (Finset.sum_eq_single (F .snd) ?_ (by simp)).symm
        · rfl
        · intro q _ hq
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => ?_
          by_contra hne
          simp only [mul_eq_zero, not_or, ite_eq_right_iff, Classical.not_imp] at hne
          exact hq (frame_eq_of_tree D x hne.1.1.1 (hg _ _ hne.1.1.2).2.2.2.1).2.2
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun x _ =>
          Finset.sum_eq_zero fun x' _ => ?_
        by_contra hne
        simp only [mul_eq_zero, not_or, ite_eq_right_iff, Classical.not_imp] at hne
        exact hp (frame_eq_of_tree D x hne.1.1.1 (hg _ _ hne.1.1.2).2.2.2.1).2.1
    · intro u _ hu
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => ?_
      by_contra hne
      simp only [mul_eq_zero, not_or, ite_eq_right_iff, Classical.not_imp] at hne
      exact hu (frame_eq_of_tree D x hne.1.1.1 (hg _ _ hne.1.1.2).2.2.2.1).1
  · refine (Finset.sum_eq_zero fun y' _ => ?_).trans (Eq.symm ?_)
    · by_contra hne
      exact hex (exists_doubles_of_matrix_ne_zero B h v v hne)
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero
        fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun x _ =>
          Finset.sum_eq_zero fun x' _ => ?_
      by_contra hne
      simp only [mul_eq_zero, not_or, star_eq_zero, ite_eq_right_iff, Classical.not_imp] at hne
      obtain ⟨⟨⟨hx, hgx⟩, -⟩, hx', hgx'⟩ := hne
      obtain ⟨e1, e2, e3, e4, e5⟩ := hg _ _ hgx
      obtain ⟨f1, f2, f3, f4, f5⟩ := hg' _ _ hgx'
      obtain ⟨D, d1, d2, d3⟩ := exists_double_of_tree x j k e1 e2 e3 e4 e5
      obtain ⟨D', d1', d2', d3'⟩ := exists_double_of_tree x' k' j' f2 f1 f3 f4 f5
      exact hex ⟨_, D, D', d1.trans hx, d2, d3, d1'.trans hx', d2', d3'⟩

end SplittingVertex

end FusionTheory
