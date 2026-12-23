import Canon.Lemmas.FurtherNotions.SmashMonoidal.Flip

/-!
# Bimorphisms out of iterated smash products

Two bimorphisms `b : (X, Y) → A` and `c : (A, Z) → W` of orthogonal spectra give the bimorphism
`(x, y ∧ z) ↦ c(b(x, y), z)` on `X` and `Y ∧ Z`.  Likewise `b : (Y, Z) → A` and `c : (X, A) → W`
give `(x ∧ y, z) ↦ c(x, b(y, z))`.

## Main definitions

* `OrthogonalSpectrum.SmashMonoidal.assocLeft`, `OrthogonalSpectrum.SmashMonoidal.assocRight`: these
  bimorphisms.

## Main results

* `OrthogonalSpectrum.SmashMonoidal.assocLeft_map`,
  `OrthogonalSpectrum.SmashMonoidal.assocRight_map`: the formulas.
-/

open ComplementaryLemmas ComplementaryLemmas.OrthogonalSmash CategoryTheory KTop Topology
open scoped Matrix

noncomputable section

namespace OrthogonalSpectrum.SmashMonoidal

variable {X Y Z A W : OrthogonalSpectrum.{0}}

section Left

variable (b : Bimorphism X Y A) (c : Bimorphism A Z W)

/-- The bimorphism `(y, z) ↦ c(b(x, y), z)` to a shift of `W`, for an element `x` of `X_a`. -/
def fixLeft {a : ℕ} (x : X.X a) : Bimorphism Y Z (leftShift a W) where
  map n m k h y z := c.map (a + n) m (a + k) (by omega) (b.map a n (a + n) rfl x y) z
  continuous_map n m k h K f := c.continuous_map (a + n) m (a + k) (by omega) (i := K)
    ⟨fun t => (b.map a n (a + n) rfl x (f t).1, (f t).2),
      (b.continuous_map a n (a + n) rfl (i := K) ⟨fun t => (x, (f t).1),
        continuous_const.prodMk f.continuous.fst⟩).prodMk f.continuous.snd⟩
  map_base n m k h y z := ⟨(congrArg (c.map _ _ _ _ · z) (b.map_base _ _ _ _ x y).2).trans
    (c.map_base _ _ _ _ (A.base _) z).1, (c.map_base _ _ _ _ _ z).2⟩
  map_equivariant n m k h B C D hD y z := by
    obtain rfl : D = blockSum h B C := Subtype.ext hD
    have h₁ := b.map_equivariant a n (a + n) rfl 1 B (blockSum rfl 1 B) rfl x y
    rw [X.act_one] at h₁
    rw [h₁]
    exact c.map_equivariant _ _ _ _ _ _ _
      (congrArg Subtype.val (blockSum_blockSum rfl (by omega) h rfl 1 B C).symm) _ _
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ y z u := c.map_σ_right _ _ _ _ _ _ _ _ _ _ _ _ _
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC y z u := by
    have e₁ : a + n + p = a + q := by omega
    have e₂ : a + q + m = a + l := by omega
    have e₃ : a + n + m = a + k := by omega
    have e₄ : a + k + p = a + l := by omega
    rw [b.map_σ_right a n p q (a + n) (a + q) h₁ rfl rfl e₁]
    refine c.map_σ_left (a + n) m p (a + q) (a + k) (a + l) e₁ e₂ e₃ e₄ (blockSum rfl 1 C)
      (fun s t r => ?_) _ z u
    obtain ⟨s₀, s, rfl⟩ := exists_join rfl s
    change (blockSum rfl 1 C).1 *ᵥ join e₄ (join e₃ (join rfl s₀ s) t) r =
      join e₂ (join e₁ (join rfl s₀ s) r) t
    rw [join_join rfl e₃ h₃ rfl, join_join rfl e₄ h₄ rfl, join_join rfl e₁ h₁ rfl,
      join_join rfl e₂ h₂ rfl, blockSum_join, OneMemClass.coe_one, Matrix.one_mulVec]
    exact congrArg (join rfl s₀) (hC s t r)

/-- The value `(1 ⊕ C) · c(b(x, y), z)` at `x` and the expression `C · i(y, z)`. -/
def evalRight {n k l : ℕ} (h : n + k = l) (x : X.X n) (w : Word Y Z k) : W.X l :=
  W.act l (blockSum h 1 w.2.1) (c.map (n + w.1.1.1) w.1.1.2 l (by have := w.1.2; omega)
    (b.map n w.1.1.1 (n + w.1.1.1) rfl x (fromK w.2.2).1) (fromK w.2.2).2)

theorem continuous_evalRight {n k l : ℕ} (h : n + k = l) {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {f : K → X.X n} (hf : Continuous f) :
    Continuous fun p : Word Y Z k × K => evalRight b c h (f p.2) p.1 := by
  refine continuous_sigma_prod fun d => ?_
  obtain ⟨⟨a, e⟩, hd⟩ := d
  have hd' : n + a + e = l := by dsimp only at hd; omega
  have h₁ : Continuous fun p : WithGeneratedByTopology KTest.{0} (Y.X a × Z.X e) × K =>
      (toK (c.map (n + a) e l hd' (b.map n a (n + a) rfl (f p.2) (fromK p.1).1) (fromK p.1).2) :
        WithGeneratedByTopology KTest.{0} (W.X l)) :=
    continuous_kify_prod (T := Y.X a × Z.X e) (T' := W.X l)
      (g := fun q => c.map (n + a) e l hd' (b.map n a (n + a) rfl (f q.2) q.1.1) q.1.2)
      fun L g => c.continuous_map (n + a) e l hd' (i := CompHaus.of (L × K))
        ⟨fun s => (b.map n a (n + a) rfl (f s.2) (g s.1).1, (g s.1).2),
          (b.continuous_map n a (n + a) rfl (i := CompHaus.of (L × K))
            ⟨fun s => (f s.2, (g s.1).1), (hf.comp continuous_snd).prodMk
              (g.continuous.comp continuous_fst).fst⟩).prodMk
                (g.continuous.comp continuous_fst).snd⟩
  exact (W.continuous_act l).comp
    (((continuous_blockSum h).comp (continuous_const.prodMk continuous_fst.fst)).prodMk
      ((WithGeneratedByTopology.continuous_equiv.comp h₁).comp
        (continuous_fst.snd.prodMk continuous_snd)))

variable (hW : HasConvenientLevels W)

/-- The map `w ↦ (1 ⊕ C) · c(b(x, y), z)` on the elements `w = C · (y ∧ z)`. -/
def evalLevel {n k l : ℕ} (h : n + k = l) (x : X.X n) : Level Y Z k → W.X l :=
  Quotient.lift (evalRight b c h x) fun w w' hw => by
    subst h
    exact hw _ (hasConvenientLevels_leftShift hW n) (fixLeft b c x)

/-- The bimorphism `(x, y ∧ z) ↦ c(b(x, y), z)`. -/
def assocLeft : Bimorphism X (smash Y Z) W where
  map n k l h x := evalLevel b c hW h x
  continuous_map n k l h K f := by
    have hf : Continuous fun q : Level Y Z k × K => evalLevel b c hW h (f q.2).1 q.1 :=
      isQuotientMap_quotient_mk'.continuous_lift_prod_left
        (continuous_evalRight b c h f.continuous.fst)
    exact hf.comp (f.continuous.snd.prodMk continuous_id)
  map_base n k l h x := Quotient.ind fun w => by
    constructor
    · refine (congrArg (W.act l _) ?_).trans (W.act_base l _)
      exact (congrArg (c.map _ _ l _ · _) (b.map_base _ _ _ _ x _).1).trans
        (c.map_base _ _ _ _ (A.base _) _).1
    · exact (congrArg (W.act l _) (c.map_base _ _ _ _ _ (Z.base k)).2).trans (W.act_base l _)
  map_equivariant n k l h B C D hD x := Quotient.ind fun w => by
    obtain rfl : D = blockSum h B C := Subtype.ext hD
    obtain ⟨⟨⟨a, e⟩, hd⟩, F, v⟩ := w
    have hd' : n + a + e = l := by dsimp only at hd; omega
    have h₁ := b.map_equivariant n a (n + a) rfl B 1 (blockSum rfl B 1) rfl x (fromK v).1
    rw [Y.act_one] at h₁
    have h₂ := c.map_equivariant (n + a) e l hd' (blockSum rfl B 1) 1
      (blockSum hd' (blockSum rfl B 1) 1) rfl (b.map n a (n + a) rfl x (fromK v).1) (fromK v).2
    rw [Z.act_one] at h₂
    change W.act l (blockSum h 1 (C * F))
        (c.map (n + a) e l hd' (b.map n a (n + a) rfl (X.act n B x) (fromK v).1) (fromK v).2) =
      W.act l (blockSum h B C) (W.act l (blockSum h 1 F)
        (c.map (n + a) e l hd' (b.map n a (n + a) rfl x (fromK v).1) (fromK v).2))
    rw [h₁, h₂, ← W.act_mul, ← W.act_mul, blockSum_blockSum rfl hd' hd h, blockSum_one,
      ← blockSum_mul, ← blockSum_mul, one_mul, mul_one, mul_one]
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x w u := by
    subst h₂ h₃
    exact (desc (fixLeft b c x) (hasConvenientLevels_leftShift hW n)).f_σ m p q h₁ w u
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x := Quotient.ind fun w u => by
    obtain ⟨⟨⟨a, e⟩, hd⟩, F, v⟩ := w
    have hd' : a + e = m := hd
    have h₅ : n + a + p = q + a := by omega
    have h₆ : q + a + e = l := by omega
    have h₇ : n + a + e = k := by omega
    have e₁ := b.map_σ_left n a p q (n + a) (q + a) h₁ rfl rfl h₅ _ (exchange_join rfl h₅ h₁ rfl)
      x (fromK v).1 u
    have e₂ (y : A.X (q + a)) := c.map_equivariant (q + a) e l h₆ (exchange n a p (by omega)) 1
      (blockSum h₆ (exchange n a p (by omega)) 1) rfl y (fromK v).2
    simp only [Z.act_one] at e₂
    have e₃ := c.map_σ_left (n + a) e p (q + a) k l h₅ h₆ h₇ h₄ _ (exchange_join h₇ h₄ h₅ h₆)
      (b.map n a (n + a) rfl x (fromK v).1) (fromK v).2 u
    change W.act l (blockSum h₂ 1 F)
        (c.map (q + a) e l h₆ (b.map q a (q + a) rfl (X.σ n p q h₁ x u) (fromK v).1) (fromK v).2) =
      W.act l C (W.σ k p l h₄ (W.act k (blockSum h₃ 1 F)
        (c.map (n + a) e k h₇ (b.map n a (n + a) rfl x (fromK v).1) (fromK v).2)) u)
    rw [e₁, e₂, e₃, σ_act, ← W.act_mul, ← W.act_mul, ← W.act_mul]
    refine congrArg (W.act l · _) (orthogonal_ext fun s => ?_)
    obtain ⟨s, r, rfl⟩ := exists_join h₄ s
    obtain ⟨s, t, rfl⟩ := exists_join h₃ s
    have e₄ : (C * extend h₄ (blockSum h₃ 1 F)).1 *ᵥ join h₄ (join h₃ s t) r =
        join h₂ (join h₁ s r) (F.1 *ᵥ t) := by
      rw [mul_mulVec, extend, blockSum_join, blockSum_join, OneMemClass.coe_one,
        OneMemClass.coe_one, Matrix.one_mulVec, Matrix.one_mulVec]
      exact hC s _ r
    refine Eq.trans ?_ e₄.symm
    obtain ⟨t, t', rfl⟩ := exists_join hd' t
    rw [mul_mulVec, mul_mulVec, ← join_join rfl h₇ hd' h₃, exchange_join h₇ h₄ h₅ h₆,
      blockSum_join, exchange_join rfl h₅ h₁ rfl, OneMemClass.coe_one, Matrix.one_mulVec,
      join_join rfl h₆ hd' h₂, blockSum_join, OneMemClass.coe_one, Matrix.one_mulVec]

theorem assocLeft_map {n m p k q l : ℕ} (h₁ : m + p = k) (h₂ : n + k = l) (h₃ : n + m = q)
    (h₄ : q + p = l) (x : X.X n) (y : Y.X m) (z : Z.X p) :
    (assocLeft b c hW).map n k l h₂ x ((pairing Y Z).map m p k h₁ y z) =
      c.map q p l h₄ (b.map n m q h₃ x y) z := by
  subst h₃
  refine Eq.trans ?_ (W.act_one l _)
  exact congrArg (W.act l · _) (blockSum_one h₂)

end Left

section Right

variable (b : Bimorphism Y Z A) (c : Bimorphism X A W) (hW : HasConvenientLevels W)

variable (X Y) in
/-- The exchange `x ∧ y ↦ y ∧ x` of the factors of a smash product. -/
def twist : smash X Y ⟶ smash Y X :=
  desc (pairing Y X).flip (hasConvenientLevels_smash Y X)

theorem twist_map {n m k : ℕ} (h : n + m = k) (h' : m + n = k) (x : X.X n) (y : Y.X m) :
    (twist X Y).f k ((pairing X Y).map n m k h x y) =
      (smash Y X).act k (exchange 0 m n (by omega)) ((pairing Y X).map m n k h' y x) :=
  eval_pairWord (pairing Y X).flip h x y

/-- The bimorphism `(x ∧ y, z) ↦ c(x, b(y, z))`. -/
def assocRight : Bimorphism (smash X Y) Z W :=
  ((assocLeft b.flip c.flip hW).precomp (𝟙 Z) (twist X Y)).flip

theorem assocRight_map {n m p k q l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = q)
    (h₄ : n + q = l) (x : X.X n) (y : Y.X m) (z : Z.X p) :
    (assocRight b c hW).map k p l h₂ ((pairing X Y).map n m k h₁ x y) z =
      c.map n q l h₄ x (b.map m p q h₃ y z) := by
  have e₁ : p + k = l := by omega
  have e₂ : m + n = k := by omega
  have e₃ : p + m = q := by omega
  have e₄ : q + n = l := by omega
  have h₅ := (assocLeft b.flip c.flip hW).map_equivariant p k l e₁ 1 (exchange 0 m n (by omega))
    (blockSum e₁ 1 (exchange 0 m n (by omega))) rfl z ((pairing Y X).map m n k e₂ y x)
  rw [Z.act_one] at h₅
  have h₆ := c.map_equivariant n q l h₄ 1 (exchange 0 m p (by omega))
    (blockSum h₄ 1 (exchange 0 m p (by omega))) rfl x (b.map m p q h₃ y z)
  rw [X.act_one] at h₆
  change W.act l (exchange 0 p k _) ((assocLeft b.flip c.flip hW).map p k l e₁ z
    ((twist X Y).f k ((pairing X Y).map n m k h₁ x y))) = _
  rw [twist_map h₁ e₂, h₅, assocLeft_map _ _ _ e₂ e₁ e₃ e₄]
  change W.act l _ (W.act l _ (W.act l _ (c.map n q l h₄ x (A.act q _ (b.map m p q h₃ y z))))) = _
  rw [h₆, ← W.act_mul, ← W.act_mul, ← W.act_mul]
  refine Eq.trans (congrArg (W.act l · _) (orthogonal_ext fun s => ?_)) (W.act_one l _)
  obtain ⟨s, r, rfl⟩ := exists_join h₄ s
  obtain ⟨r, t, rfl⟩ := exists_join h₃ r
  simp only [mul_mulVec, blockSum_join, exchange_zero_join h₃ e₃, exchange_zero_join h₄ e₄,
    join_join e₃ e₄ e₂ e₁, exchange_zero_join e₂ h₁, exchange_zero_join e₁ h₂,
    join_join h₁ h₂ h₃ h₄, OneMemClass.coe_one, Matrix.one_mulVec]

end Right

end OrthogonalSpectrum.SmashMonoidal
