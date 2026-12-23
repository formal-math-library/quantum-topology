import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Killing finite cocycles along finite surjections of groups

For a finite group `G` and a finite representation `A`, every inhomogeneous cocycle of degree at
least two becomes a coboundary after pulling it back along some surjection of a finite group
onto `G`.  The proof shifts the degree with the embedding of `A` into the functions `G → A`
under right translations, which are acyclic; a `1`-cocycle with values in the quotient lifts
after pulling back to the subgroup of the semidirect product that lies over its graph.

* `HigherFusion.Reduction.exists_surjective_comp_eq_d`: the statement.
-/

universe u

open CategoryTheory

namespace HigherFusion.Reduction

variable {k G : Type u} [CommRing k] [Group G]

open inhomogeneousCochains

/-- Inhomogeneous cochains pull back compatibly with the differential. -/
theorem d_comp_hom {K : Type u} [Group K] {A : Rep.{u} k G} {B : Rep.{u} k K} (π : K →* G)
    (φ : Rep.res π A ⟶ B) {n : ℕ} (c : (Fin n → G) → A) (g : Fin (n + 1) → K) :
    d B n (fun x ↦ φ.hom (c (π ∘ x))) g = φ.hom (d A n c (π ∘ g)) := by
  simpa [d_hom_apply, Fin.comp_contractNth] using! (Rep.hom_comm_apply φ _ _).symm

variable (A : Rep.{u} k G)

/-- The representation of `G` on the functions `G → A` by right translation. -/
noncomputable abbrev translates : Rep k G :=
  Rep.of (X := G → A)
    { toFun g := LinearMap.funLeft k A (· * g)
      map_one' := by ext f x; simp
      map_mul' g h := by ext f x; simp [mul_assoc] }

/-- The embedding of `A` into the functions `G → A`, sending `a` to `x ↦ x • a`. -/
noncomputable def toTranslates : A ⟶ translates A :=
  Rep.ofHom
    { toLinearMap := LinearMap.pi fun x ↦ A.ρ x
      isIntertwining' g := by ext a x; simp [map_mul] }

theorem toTranslates_apply (a : A) (x : G) : (toTranslates A).hom a x = A.ρ x a := rfl

theorem toTranslates_injective : Function.Injective (toTranslates A).hom := by
  intro a b h
  have h1 := congrFun h 1
  rwa [toTranslates_apply, toTranslates_apply, map_one, Module.End.one_apply,
    Module.End.one_apply] at h1

omit [Group G] in
theorem contractNth_zero_cons [Mul G] {m : ℕ} (x : G) (g : Fin (m + 1) → G) :
    Fin.contractNth 0 (· * ·) (Fin.cons x g) = Fin.cons (x * g 0) (fun i ↦ g i.succ) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]; simp
  | succ i => rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]; simp

omit [Group G] in
theorem contractNth_succ_cons [Mul G] {m : ℕ} (j : Fin (m + 1)) (x : G) (g : Fin (m + 1) → G) :
    Fin.contractNth j.succ (· * ·) (Fin.cons x g) =
      Fin.cons x (Fin.contractNth j (· * ·) g) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]; simp
  | succ i =>
    rw [Fin.cons_succ]
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp [h]),
        Fin.contractNth_apply_of_lt _ _ _ _ h]
      simp
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp [h]),
        Fin.contractNth_apply_of_eq _ _ _ _ h]
      simp
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp [h]),
        Fin.contractNth_apply_of_gt _ _ _ _ h]
      simp

/-- A cocycle is the coboundary of the cochain `g ↦ (x ↦ c (x, g))` of functions. -/
theorem d_translates_eq {m : ℕ} (c : (Fin (m + 1) → G) → A) (hc : d A (m + 1) c = 0)
    (g : Fin (m + 1) → G) :
    d (translates A) m (fun y x ↦ c (Fin.cons x y)) g = (toTranslates A).hom (c g) := by
  funext x
  have h : A.ρ x (c g) + _ = 0 := congrFun hc (Fin.cons x g)
  simp only [Fin.sum_univ_succ (n := m + 1), Fin.val_zero, Fin.val_succ, contractNth_zero_cons,
    contractNth_succ_cons] at h
  change A.ρ x (c g) + _ = 0 at h
  simp only [d_hom_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  change _ + _ = A.ρ x (c g)
  simp only [pow_succ', pow_zero, neg_mul, one_mul, mul_one, neg_smul, one_smul,
    Finset.sum_neg_distrib, neg_neg] at h ⊢
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  change -((c (Fin.cons (x * g 0) fun i ↦ g i.succ) + _) - _) = _
  abel

/-- If a cochain of functions differs from a cocycle only by values in `A`, the cocycle is a
coboundary. -/
theorem exists_d_eq_of_sub {K : Type u} [Group K] (π : K →* G) {m : ℕ}
    (c : (Fin (m + 1) → G) → A) (hc : d A (m + 1) c = 0)
    (w : (Fin m → K) → (Rep.res π (translates A)))
    (hw : d (Rep.res π (translates A)) m w = 0)
    (hmem : ∀ x, (fun y ↦ c (Fin.cons y (π ∘ x))) - w x ∈
      LinearMap.range (toTranslates A).hom.toLinearMap) :
    ∃ b : (Fin m → K) → (Rep.res π A), d (Rep.res π A) m b = fun x ↦ c (π ∘ x) := by
  choose b hb using hmem
  refine ⟨b, funext fun g ↦ toTranslates_injective A ?_⟩
  refine (d_comp_hom (A := Rep.res π A) (B := Rep.res π (translates A)) (MonoidHom.id K)
    ((Rep.resFunctor π).map (toTranslates A)) b g).symm.trans ?_
  refine Eq.trans ?_ (d_translates_eq A c hc (π ∘ g))
  refine Eq.trans ?_ (d_comp_hom π (𝟙 (Rep.res π (translates A)))
    (fun y x ↦ c (Fin.cons x y)) g)
  have e : (fun x ↦ ((Rep.resFunctor π).map (toTranslates A)).hom (b (MonoidHom.id K ∘ x))) =
      (fun x ↦ (fun y ↦ c (Fin.cons y (π ∘ x)))) - w := funext hb
  refine (congrArg (fun f ↦ d (Rep.res π (translates A)) m f g) e).trans ?_
  rw [map_sub, hw, sub_zero]
  rfl

/-- Right translation as an action of `G` by automorphisms of the group of functions `G → A`. -/
noncomputable def translateAut : G →* MulAut (Multiplicative (G → A)) where
  toFun g := (LinearEquiv.funCongrLeft k A (Equiv.mulRight g)).toAddEquiv.toMultiplicative
  map_one' := by ext f : 1; exact congrArg Multiplicative.ofAdd (funext fun x ↦ by simp)
  map_mul' g h := by
    ext f : 1
    exact congrArg Multiplicative.ofAdd (funext fun x ↦
      congrArg f.toAdd (by simp [mul_assoc]))

/-- For a finite group and finite coefficients, a cocycle of degree at least two becomes a
coboundary along some surjection from a finite group. -/
theorem exists_surjective_comp_eq_d [Finite G] (A : Rep.{u} k G) [Finite A] {m : ℕ}
    (c : (Fin (m + 2) → G) → A) (hc : d A (m + 2) c = 0) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (π : K →* G), Function.Surjective π ∧
      ∃ b : (Fin (m + 1) → K) → (Rep.res π A),
        d (Rep.res π A) (m + 1) b = fun x ↦ c (π ∘ x) := by
  induction m generalizing A with
  | zero =>
    let W := LinearMap.range (toTranslates A).hom.toLinearMap
    have hW : ∀ g, W ≤ W.comap ((translates A).ρ g) := by
      rintro g _ ⟨a, rfl⟩
      exact ⟨A.ρ g a, Rep.hom_comm_apply (toTranslates A) g a⟩
    let y : G → (G → A) ⧸ W := fun g ↦ W.mkQ fun x ↦ c (Fin.cons x fun _ ↦ g)
    have hy : ∀ g g', y (g * g') = y g + W.mapQ W ((translates A).ρ g) (hW g) (y g') := by
      intro g g'
      have h : W.mkQ (d (translates A) 1 (fun y x ↦ c (Fin.cons x y)) ![g, g']) = 0 := by
        rw [d_translates_eq A c hc]
        exact (Submodule.Quotient.mk_eq_zero W).2 ⟨_, rfl⟩
      have e0 : Fin.contractNth 0 (· * ·) ![g, g'] = fun _ ↦ g * g' := by
        funext i; fin_cases i; rfl
      have e1 : Fin.contractNth 1 (· * ·) ![g, g'] = fun _ ↦ g := by
        funext i; fin_cases i; rfl
      have e2 : (fun i : Fin 1 ↦ ![g, g'] i.succ) = fun _ ↦ g' := by
        funext i; fin_cases i; rfl
      simp only [d_hom_apply, e2, map_add] at h
      simp at h
      rw [e0, e1] at h
      change W.mapQ W _ (hW g) (y g') + (-y (g * g') + y g) = 0 at h
      rw [← sub_eq_zero, ← neg_eq_zero, ← h]
      abel
    have hy1 : y 1 = 0 := by
      have h := hy 1 1
      have e : W.mapQ W _ (hW 1) (y 1) = y 1 := congrArg W.mkQ (funext fun x ↦ by simp)
      rwa [mul_one, e, left_eq_add] at h
    let S : Subgroup (Multiplicative (G → A) ⋊[translateAut A] G) :=
      { carrier := {p | W.mkQ p.left.toAdd = y p.right}
        one_mem' := by simp [hy1]
        mul_mem' := by
          intro p q hp hq
          simp only [Set.mem_ofPred_eq, SemidirectProduct.mul_right, hy] at hp hq ⊢
          rw [← hp, ← hq]
          rfl
        inv_mem' := by
          intro p hp
          simp only [Set.mem_ofPred_eq, SemidirectProduct.inv_right] at hp ⊢
          have h := hy p.right⁻¹ p.right
          rw [inv_mul_cancel, hy1, ← hp] at h
          rw [eq_neg_of_add_eq_zero_left h.symm]
          rfl }
    have : Finite (Multiplicative (G → A) ⋊[translateAut A] G) :=
      Finite.of_equiv _ SemidirectProduct.equivProd.symm
    let π : S →* G := SemidirectProduct.rightHom.comp S.subtype
    refine ⟨S, inferInstance, inferInstance, π, fun g ↦ ?_, ?_⟩
    · obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W (y g)
      exact ⟨⟨⟨Multiplicative.ofAdd v, g⟩, hv⟩, rfl⟩
    · let z : (Fin 1 → S) → (Rep.res π (translates A)) := fun x ↦ (x 0).1.left.toAdd
      refine exists_d_eq_of_sub A π c hc z (funext fun x ↦ ?_) fun x ↦ ?_
      · simp [d_hom_apply, Fin.sum_univ_two, z, Fin.contractNth]
        exact add_neg_cancel _
      · refine (Submodule.Quotient.eq W).1 (Eq.trans ?_ ((x 0).2 : W.mkQ _ = _).symm)
        exact congrArg (fun f ↦ W.mkQ fun z ↦ c (Fin.cons z f))
          (funext fun i ↦ by fin_cases i; rfl)
  | succ m ih =>
    let W := LinearMap.range (toTranslates A).hom.toLinearMap
    have hW : ∀ g, W ≤ W.comap ((translates A).ρ g) := by
      rintro g _ ⟨a, rfl⟩
      exact ⟨A.ρ g a, Rep.hom_comm_apply (toTranslates A) g a⟩
    let Q := Rep.quotient (translates A) W hW
    let q : translates A ⟶ Q := Rep.mkQ _ W hW
    let y : (Fin (m + 2) → G) → Q := fun g ↦ q.hom fun x ↦ c (Fin.cons x g)
    have : Finite Q := Finite.of_surjective _ (Submodule.mkQ_surjective W)
    have hy : d Q (m + 2) y = 0 := funext fun g ↦ by
      refine (d_comp_hom (A := translates A) (B := Q) (MonoidHom.id G) q
        (fun g x ↦ c (Fin.cons x g)) g).trans ?_
      rw [d_translates_eq A c hc]
      exact (Submodule.Quotient.mk_eq_zero W).2 ⟨_, rfl⟩
    obtain ⟨K, _, _, π, hπ, z, hz⟩ := ih Q y hy
    choose w hw using fun x ↦ Submodule.mkQ_surjective W (z x)
    refine ⟨K, inferInstance, inferInstance, π, hπ, ?_⟩
    refine exists_d_eq_of_sub A π c hc (d (Rep.res π (translates A)) (m + 1) w) ?_ fun x ↦ ?_
    · exact congr($(groupCohomology.inhomogeneousCochains.d_comp_d (m + 1)
        (Rep.res π (translates A))).hom w)
    · refine (Submodule.Quotient.eq W).1 ?_
      refine (congrFun hz x).symm.trans ?_
      refine Eq.trans ?_ (d_comp_hom (A := Rep.res π (translates A)) (B := Rep.res π Q)
        (MonoidHom.id K) ((Rep.resFunctor π).map q) w x)
      exact congrArg (fun f ↦ d (Rep.res π Q) (m + 1) f x) (funext fun v ↦ (hw v).symm)

end HigherFusion.Reduction
