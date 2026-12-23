/-
Families of groups with the same restrictions of cocycles agree in a common completion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Family
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.FamilyRestrictions

/-!
# Families of groups with the same cocycles

Boundary groups `L i` are mapped to groups `X v`, and these to a group `P` with finite quotients.
For another family of groups `Y w` the maps from the `L i` to `P` are conjugate.  If almost the same
functions on the `L i` are restrictions of cocycles of the two families, with values in functions on
the finite quotients, and two-cycles on the `L i` bound in both families and detect stable sets,
then the two families have the same images in `P`, with the same boundary groups.

## Main definitions

* `Canon.ProfiniteBoundary.DetectsStableSets`: the pairing of square summable cocycles over a stable
  set is zero only for trivial sets.
* `Canon.ProfiniteBoundary.IsFamilySpace`: almost all restrictions of cocycles of a family.

## Main results

* `Canon.ProfiniteBoundary.mem_range_iff_of_isFamilySpace`: the families have the same images.
-/

open Filter Function Module

noncomputable section

namespace Canon.ProfiniteBoundary

section Twist

variable {P κ : Type*} [Group P] [Fintype κ] {G : ℕ → Type} [∀ k, Group (G k)]
  [∀ k, Fintype (G k)] {π : ∀ k, P →* G k} {E E' : ∀ k, Submodule ℝ (EuclideanSpace ℝ (κ × G k))}

/-- Locality of projections after a right translation of every component. -/
theorem exists_eventually_norm_starProjection_sub_le_of_translate {q : κ → P}
    (h : ∀ k z, z ∈ E k ↔
      WithLp.toLp 2 (fun m : κ × G k => z (m.1, m.2 * π k (q m.1))) ∈ E' k)
    {r : κ × P → κ × P → Prop}
    (hr : ∀ n, ∀ ε > 0, ∃ y : κ × P →₀ ℝ, (∀ m ∈ y.support, r n m) ∧ ∀ᶠ k in atTop,
      ‖(E' k).starProjection (pushVec (Prod.map id (π k)) (.single n 1)) -
        pushVec (Prod.map id (π k)) y‖ ≤ ε) (n : κ × P) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : κ × P →₀ ℝ,
      (∀ m ∈ y.support, r (n.1, n.2 * (q n.1)⁻¹) (m.1, m.2 * (q m.1)⁻¹)) ∧ ∀ᶠ k in atTop,
        ‖(E k).starProjection (pushVec (Prod.map id (π k)) (.single n 1)) -
          pushVec (Prod.map id (π k)) y‖ ≤ ε := by
  classical
  let σ : κ × P ≃ κ × P := (Equiv.refl κ).prodShear fun m => Equiv.mulRight (q m)
  let τ (k : ℕ) : κ × G k ≃ κ × G k := (Equiv.refl κ).prodShear fun m => Equiv.mulRight (π k (q m))
  let T (k : ℕ) : EuclideanSpace ℝ (κ × G k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (κ × G k) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (τ k)
  have hT (k : ℕ) (y : κ × P →₀ ℝ) : T k (pushVec (Prod.map id (π k)) y) =
      pushVec (Prod.map id (π k)) (y.mapDomain σ) := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, hy, hz, Finsupp.mapDomain_add, map_add]
    | single n a =>
      rw [Finsupp.mapDomain_single, pushVec_single, pushVec_single, map_smul]
      refine congrArg (a • ·) ?_
      rw [LinearIsometryEquiv.piLpCongrLeft_single]
      simp [τ, σ]
  have hE (k : ℕ) : E k = (E' k).map ((T k).toLinearEquiv : _ →ₗ[ℝ] EuclideanSpace ℝ (κ × G k)) :=
    Submodule.ext fun z => by
      have hz : (T k).symm z = WithLp.toLp 2 fun m : κ × G k => z (m.1, m.2 * π k (q m.1)) := by
        ext m
        simp [T, τ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
      rw [Submodule.mem_map_equiv, h, ← hz]
      exact Iff.rfl
  obtain ⟨y, hy, hyk⟩ := hr (n.1, n.2 * (q n.1)⁻¹) ε hε
  refine ⟨y.mapDomain σ, fun m hm => ?_, hyk.mono fun k hk => ?_⟩
  · obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
    simpa [σ] using hy m' hm'
  · have hn : pushVec (Prod.map id (π k)) (.single n 1) =
        T k (pushVec (Prod.map id (π k)) (.single (n.1, n.2 * (q n.1)⁻¹) 1)) := by
      rw [hT, Finsupp.mapDomain_single]
      simp [σ]
    rw [hn, hE, Submodule.starProjection_map_apply, LinearIsometryEquiv.symm_apply_apply, ← hT,
      ← map_sub, LinearIsometryEquiv.norm_map]
    exact hk

end Twist

/-- Two-cycles `d i` on groups `L i` over a group `X` detect stable sets: if the pairing of square
summable cocycles of `X` vanishes over subsets which are stable under the `L i`, and also over all
of `X`, then all the subsets are empty or all are everything. -/
def DetectsStableSets {J : Type*} [Fintype J] {L : J → Type*} [∀ i, Group (L i)] {X : Type*}
    [Group X] (a : ∀ i, L i →* X) (d : ∀ i, L i × L i →₀ ℝ) : Prop :=
  ∀ T : J → Set X, (∀ i x g, x * a i g ∈ T i ↔ x ∈ T i) →
    (∀ z : Fin 2 → X → X → ℝ, (∀ l, IsCocycle (MonoidHom.id X) (z l)) →
      (∀ l g, Summable fun x => z l g x ^ 2) → ∀ T' ∈ ({T, fun _ => Set.univ} : Set (J → Set X)),
        ∑ i, Finsupp.linearCombination ℝ (fun g : L i × L i => ∑' x : T' i,
          z 0 (a i g.1) x * z 1 (a i g.2) (x * a i g.1)) (d i) = 0) →
    (∀ i, T i = ∅) ∨ ∀ i, T i = Set.univ

section Family

variable {P : Type*} [Group P] {G : ℕ → Type} [∀ k, Group (G k)] [∀ k, Fintype (G k)]
  {π : ∀ k, P →* G k} {I : Type} [Fintype I] {L : I → Type} [∀ i, Group (L i)]
  {F : ∀ i, Finset (L i)} {V : Type} {X : V → Type} [∀ v, Group (X v)] {u : ∀ v, X v →* P}
  {v : I → V} {a : ∀ v₀ (i : {i // v i = v₀}), L i →* X v₀}

variable (F a) in
/-- Finitely many elements of the boundary groups in the groups of a family. -/
def boundaryElements (v₀ : V) (m : Σ i, F i) (h : v m.1 = v₀) : X v₀ := a v₀ ⟨m.1, h⟩ m.2

variable (π u a F) in
/-- Invariant spaces of functions on finite quotients which are almost all the restrictions of
cocycles of a family of groups `X v` to finitely many elements of boundary groups `L i`. -/
structure IsFamilySpace (E : ∀ k, Submodule ℝ (EuclideanSpace ℝ ((Σ i, F i) × G k))) : Prop where
  /-- The functions are restrictions of cocycles. -/
  le : ∀ k, E k ≤ familyRestrictions (π k) u v Sigma.fst (boundaryElements F a)
  /-- Left translations keep the spaces. -/
  translate_mem : ∀ k g, ∀ z ∈ E k,
    WithLp.toLp 2 (fun m : (Σ i, F i) × G k => z (m.1, g * m.2)) ∈ E k
  /-- The codimension is small compared with the order of the quotient. -/
  finrank_le : ∀ ε > 0, ∀ᶠ k in atTop,
    (finrank ℝ (familyRestrictions (π k) u v Sigma.fst (boundaryElements F a)) : ℝ) ≤
      finrank ℝ (E k) + ε * Fintype.card (G k)

omit [Fintype I] in
/-- Restrictions of cocycles of one of the groups, extended by zero. -/
theorem toLp_extend_mem_familyRestrictions {v₀ : V} {Q : Type*} [Group Q] {f : P →* Q}
    {e : EuclideanSpace ℝ ((Σ i : {i | v i = v₀}, F i) × Q)}
    (he : e ∈ restrictions (f.comp (u v₀)) (fun m : Σ i : {i | v i = v₀}, F i => a v₀ m.1 m.2)
      Sigma.fst) :
    WithLp.toLp 2 (extend (Prod.map (inclusion F {i | v i = v₀}) id) e.ofLp 0) ∈
      familyRestrictions f u v Sigma.fst (boundaryElements F a) := by
  classical
  obtain ⟨w, hw, t, ht⟩ := he
  refine ⟨fun v₁ => if h : v₁ = v₀ then h ▸ w else 0, fun v₁ => ?_,
    fun i => if h : v i = v₀ then t ⟨i, h⟩ else 0, ?_⟩
  · by_cases h : v₁ = v₀
    · subst h
      simpa using hw
    · simp only [h, dite_false]
      exact fun _ _ _ => by simp
  · rintro ⟨i, g⟩ x
    by_cases h : v i = v₀
    · subst h
      have h1 : extend (Prod.map (inclusion F {j | v j = v i}) id) e.ofLp 0 (⟨i, g⟩, x) =
          e (⟨⟨i, rfl⟩, g⟩, x) := ((inclusion_injective {j | v j = v i}).prodMap
            injective_id).extend_apply e.ofLp 0 (⟨⟨i, rfl⟩, g⟩, x)
      simp [h1, ht, boundaryElements]
    · have h1 : extend (Prod.map (inclusion F {j | v j = v₀}) id) e.ofLp 0 (⟨i, g⟩, x) = 0 :=
        extend_apply' _ _ _ fun ⟨n, hn⟩ => h <| by
          have h2 : n.1.1.1 = i := congrArg (fun m : (Σ i, F i) × Q => m.1.1) hn
          exact h2 ▸ n.1.1.2
      simp [h1, h]

variable [∀ v, Group.IsFinitelyPresented (X v)]
  {W : Type} {Y : W → Type} [∀ w, Group (Y w)] [∀ w, Group.IsFinitelyPresented (Y w)]
  {u' : ∀ w, Y w →* P} {w : I → W} {b : ∀ w₀ (i : {i // w i = w₀}), L i →* Y w₀}
  {E E' : ∀ k, Submodule ℝ (EuclideanSpace ℝ ((Σ i, F i) × G k))} {q : I → P}
  {d : ∀ i, L i × L i →₀ ℝ}

/-- The images of the groups of one family lie in those of another one with the same restrictions of
cocycles. -/
theorem forall_mem_range_of_isFamilySpace (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1)
    (hF : ∀ i, ∀ g ∈ (d i).support, g.1 ∈ F i ∧ g.2 ∈ F i) (hu : ∀ v, Injective (u v))
    (hA : IsFamilySpace π F u a E) (hB : IsFamilySpace π F u' b E')
    (hEE' : ∀ k z, z ∈ E k ↔
      WithLp.toLp 2 (fun m : (Σ i, F i) × G k => z (m.1, m.2 * π k (q m.1.1))) ∈ E' k)
    (hq : ∀ i g, u' _ (b _ ⟨i, rfl⟩ g) = q i * u _ (a _ ⟨i, rfl⟩ g) * (q i)⁻¹)
    (hc : ∀ k, ∀ e ∈ E k, ∀ e' ∈ E k,
      pairing (π k) (chain F d fun i g => u _ (a _ ⟨i, rfl⟩ g)) e e' = 0)
    (hd : ∀ v₀ [Fintype {i // v i = v₀}], DetectsStableSets (a v₀) fun i => d i) {i j : I}
    (hij : v i = v j) :
    w i = w j ∧ ∀ p ∈ (u (v i)).range, q i * p * (q j)⁻¹ ∈ (u' (w i)).range := by
  classical
  -- the relation given by the second family
  let r : Setoid (I × P) :=
    { r m n := w m.1 = w n.1 ∧ q m.1 * m.2⁻¹ * n.2 * (q n.1)⁻¹ ∈ (u' (w m.1)).range
      iseqv :=
        { refl m := ⟨rfl, by simp [one_mem]⟩
          symm {m n} h := ⟨h.1.symm, h.1 ▸ by simpa [mul_assoc] using inv_mem h.2⟩
          trans {l m n} h h' := ⟨h.1.trans h'.1, by
            convert mul_mem h.2 (h.1 ▸ h'.2) using 1
            group⟩ } }
  have hr : ∀ i g p, r (i, p) (i, p * u _ (a _ ⟨i, rfl⟩ g)) := fun i g p =>
    ⟨rfl, b _ ⟨i, rfl⟩ g, by simp [hq, mul_assoc]⟩
  have hcast : ∀ v₀ (n : {n // v n = v₀}) g, u _ (a _ ⟨n.1, rfl⟩ g) = u v₀ (a v₀ n g) := by
    rintro _ ⟨n, rfl⟩ g
    rfl
  have hE : ∀ n : (Σ i, F i) × P, ∀ ε > 0, ∃ y : (Σ i, F i) × P →₀ ℝ,
      (∀ m ∈ y.support, r (n.1.1, n.2) (m.1.1, m.2)) ∧ ∀ᶠ k in atTop,
        ‖(E k).starProjection (pushVec (Prod.map id (π k)) (.single n 1)) -
          pushVec (Prod.map id (π k)) y‖ ≤ ε := fun n ε hε => by
    obtain ⟨y, hy, hyk⟩ := exists_eventually_norm_starProjection_sub_le_of_translate
      (q := fun m : Σ i, F i => q m.1) hEE' (fun n ε hε =>
        exists_eventually_norm_starProjection_sub_le hB.le hB.translate_mem hB.finrank_le n hε) n hε
    refine ⟨y, fun m hm => ⟨(hy m hm).1.symm, ?_⟩, hyk⟩
    simpa [mul_assoc] using (hy m hm).2
  have key (H : Set (I × P)) (hH : ∀ m n, r m n → (m ∈ H ↔ n ∈ H)) (v₀ : V)
      {z : Fin 2 → X v₀ → X v₀ → ℝ} (hz : ∀ i, IsCocycle (MonoidHom.id (X v₀)) (z i))
      (hz2 : ∀ i g, Summable fun x => z i g x ^ 2) :=
    sum_linearCombination_tsum_eq_zero (J := {i | v i = v₀}) (b := a v₀) hπ hF hr hE hc hH
      (fun n _ => eventually_norm_starProjection_sub_familyRestrictions_le hA.le hA.translate_mem
        hA.finrank_le n) (hu v₀) (hcast v₀)
        (fun k e he => toLp_extend_mem_familyRestrictions he) hz hz2
  let T (n : {n // v n = v i}) : Set (X (v i)) := {x | r (i, 1) (n.1, u _ x)}
  have hT := hd (v i) T (fun n x g => ?_) fun z hz hz2 T' hT' => ?_
  · rcases hT with h | h
    · exact absurd (h ⟨i, rfl⟩) (Set.Nonempty.ne_empty ⟨1, by simp [T]⟩)
    · have h1 (x : X (v i)) : r (i, 1) (j, u _ x) := (h ⟨j, hij.symm⟩).ge (Set.mem_univ x)
      refine ⟨(h1 1).1, ?_⟩
      rintro _ ⟨x, rfl⟩
      simpa using (h1 x).2
  · have h1 : u (v i) (x * a (v i) n g) = u (v i) x * u _ (a _ ⟨n.1, rfl⟩ g) := by
      rw [map_mul, hcast]
    exact ⟨fun h => r.trans h (h1 ▸ r.symm (hr _ _ _)), fun h => r.trans h (h1 ▸ hr _ _ _)⟩
  · rcases hT' with rfl | rfl
    · exact key {n | r (i, 1) n} (fun m n h => ⟨fun h' => r.trans h' h,
        fun h' => r.trans h' (r.symm h)⟩) (v i) hz hz2
    · exact key Set.univ (fun _ _ _ => Iff.rfl) (v i) hz hz2

/-- **Families of groups with the same restrictions of cocycles have the same images** in a common
completion, and the same boundary groups belong to them. -/
theorem mem_range_iff_of_isFamilySpace (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1)
    (hF : ∀ i, ∀ g ∈ (d i).support, g.1 ∈ F i ∧ g.2 ∈ F i) (hu : ∀ v, Injective (u v))
    (hu' : ∀ w, Injective (u' w)) (hA : IsFamilySpace π F u a E) (hB : IsFamilySpace π F u' b E')
    (hEE' : ∀ k z, z ∈ E k ↔
      WithLp.toLp 2 (fun m : (Σ i, F i) × G k => z (m.1, m.2 * π k (q m.1.1))) ∈ E' k)
    (hq : ∀ i g, u' _ (b _ ⟨i, rfl⟩ g) = q i * u _ (a _ ⟨i, rfl⟩ g) * (q i)⁻¹)
    (hc : ∀ k, ∀ e ∈ E k, ∀ e' ∈ E k,
      pairing (π k) (chain F d fun i g => u _ (a _ ⟨i, rfl⟩ g)) e e' = 0)
    (hc' : ∀ k, ∀ e ∈ E' k, ∀ e' ∈ E' k,
      pairing (π k) (chain F d fun i g => u' _ (b _ ⟨i, rfl⟩ g)) e e' = 0)
    (hd : ∀ v₀ [Fintype {i // v i = v₀}], DetectsStableSets (a v₀) fun i => d i)
    (hd' : ∀ w₀ [Fintype {i // w i = w₀}], DetectsStableSets (b w₀) fun i => d i) (i j : I) :
    (v i = v j ↔ w i = w j) ∧ (v i = v j → ∀ p,
      p ∈ (u (v i)).range ↔ q i * p * (q j)⁻¹ ∈ (u' (w i)).range) := by
  have h1 {i j : I} (hij : v i = v j) :=
    forall_mem_range_of_isFamilySpace hπ hF hu hA hB hEE' hq hc hd hij
  have h2 {i j : I} (hij : w i = w j) :=
    forall_mem_range_of_isFamilySpace (q := fun i => (q i)⁻¹) hπ hF hu' hB hA (fun k z => by
      rw [hEE']
      simp) (fun i g => by simp [hq, mul_assoc]) hc' hd' hij
  refine ⟨⟨fun h => (h1 h).1, fun h => (h2 h).1⟩, fun h p => ⟨(h1 h).2 p, fun hp => ?_⟩⟩
  simpa [mul_assoc] using (h2 (h1 h).1).2 _ hp

end Family

end Canon.ProfiniteBoundary
