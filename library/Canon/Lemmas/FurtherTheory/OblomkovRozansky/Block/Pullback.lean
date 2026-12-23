import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Group
import Canon.Lemmas.MatrixFactorization.ProductSpace
import Canon.MatrixFactorization.Equivariant.Category

/-!
# From the strands of a block to all strands

The group for `n` strands projects to that for a block of them.  Along this projection a space for
the block is one for `n` strands, and a factorization on it is equivariant for the larger group.

## Main definitions

* `FurtherTheory.inflateSpace`: the space with the action of the larger group.
* `FurtherTheory.inflateHomotopy`: the functor on factorizations.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory

variable {a r n ℓ : ℕ} (h : a + r ≤ n) {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- A space for a block of strands, with the action of the group for `n` strands through its
projection to that for the block. -/
abbrev inflateSpace (S : BorelSpace G R₀ r ℓ) : BorelSpace G R₀ n ℓ where
  Point := S.Point
  action := MulAction.compHom S.Point (blockHom G ℓ h)
  ring := S.ring
  regular_inv := S.regular_inv
  regular_smul f hf :=
    prodRing_comp_map (blockHom G ℓ h) id (fun _ => comp_blockHom_mem h) (fun _ h => h)
      (S.regular_smul f hf)

/-! ### Forms -/

section Forms

variable {Z W : Type*} [AddCommGroup W]

/-- A form on the Lie algebras of the block, as one on those for `n` strands. -/
abbrev inflateForm (m : Finset (Root r ℓ) → Z → W) : Finset (Root n ℓ) → Z → W :=
  Forms.comap (blockRoot h) id m

/-- A property of the coefficients of such a form. -/
theorem inflateForm_cases {P : Finset (Root n ℓ) → (Z → W) → Prop}
    {m : Finset (Root r ℓ) → Z → W} (h₁ : ∀ U, P (U.map (blockRoot h)) (m U))
    (h₀ : ∀ T, (∀ U : Finset (Root r ℓ), T ≠ U.map (blockRoot h)) → P T 0)
    (T : Finset (Root n ℓ)) : P T (inflateForm h m T) := by
  by_cases hT : ∃ U : Finset (Root r ℓ), T = U.map (blockRoot h)
  · obtain ⟨U, rfl⟩ := hT
    rw [inflateForm, Forms.comap_apply_map]
    exact h₁ U
  · push Not at hT
    rw [inflateForm, Forms.comap_apply_of_forall_ne _ _ hT]
    exact h₀ T hT

theorem inflateForm_add (x y : Finset (Root r ℓ) → Z → W) :
    inflateForm h (x + y) = inflateForm h x + inflateForm h y :=
  Forms.comap_add id x y

theorem inflateForm_sum {α : Type*} (s : Finset α) (g : α → Finset (Root r ℓ) → Z → W) :
    inflateForm h (∑ b ∈ s, g b) = ∑ b ∈ s, inflateForm h (g b) :=
  map_sum (AddMonoidHom.mk' (inflateForm h) (inflateForm_add h)) g s

theorem inflateForm_sub (x y : Finset (Root r ℓ) → Z → W) :
    inflateForm h (x - y) = inflateForm h x - inflateForm h y :=
  map_sub (AddMonoidHom.mk' (inflateForm h) (inflateForm_add h)) x y

theorem inflateForm_single_empty (v : W) :
    inflateForm (Z := Z) (ℓ := ℓ) h (Forms.single ∅ fun _ => v) = Forms.single ∅ fun _ => v := by
  rw [inflateForm, Forms.comap_single, Finset.map_empty]

end Forms

variable {S : BorelSpace G R₀ r ℓ} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G r ℓ) W}

theorem isRationalRep_comp_blockHom (hρ : IsRationalRep R₀ ρ) :
    IsRationalRep R₀ (ρ.comp (blockHom G ℓ h)) :=
  fun v => comp_mem_regularMaps (fun g => blockHom G ℓ h g) (fun _ => comp_blockHom_mem h) (hρ v)

theorem lie_inflate (b : Root r ℓ) (f : S.Point → W) :
    (inflateSpace h S).lie (ρ.comp (blockHom G ℓ h)) (blockRoot h b) f = S.lie ρ b f := by
  rw [lie, lie]
  congr 1
  funext t z
  show ρ (blockHom G ℓ h (rootSubgroup (blockRoot h b) t))
    (f (blockHom G ℓ h (rootSubgroup (blockRoot h b) t)⁻¹ • z)) = _
  rw [map_inv, blockHom_rootSubgroup]
  rfl

theorem lie_inflate_of_notMem {b : Root n ℓ} (hb : b ∉ Set.range (blockRoot h)) (f : S.Point → W) :
    (inflateSpace h S).lie (ρ.comp (blockHom G ℓ h)) b f = 0 := by
  rw [lie, show (fun t => (inflateSpace h S).mapRep (ρ.comp (blockHom G ℓ h))
    (rootSubgroup b t) f) = fun _ => f from ?_]
  · exact curveDeriv_const _
  funext t z
  show ρ (blockHom G ℓ h (rootSubgroup b t)) (f (blockHom G ℓ h (rootSubgroup b t)⁻¹ • z)) = _
  rw [map_inv, blockHom_rootSubgroup_of_notMem h hb, inv_one, one_smul, map_one,
    Module.End.one_apply]

theorem bracketForm_inflate (b : Root r ℓ) (m : Finset (Root r ℓ) → S.Point → W) :
    (inflateSpace h S).bracketForm (blockRoot h b) (inflateForm h m) =
      inflateForm h (S.bracketForm b m) := by
  have he := blockRoot_strictMono (ℓ := ℓ) h
  have hj : ∀ j : {j : Fin r // b.row < j ∧ j < b.col},
      (blockRoot h b).row < blockIndex h j ∧ blockIndex h j < (blockRoot h b).col := fun j =>
    ⟨(blockIndex h).strictMono j.2.1, (blockIndex h).strictMono j.2.2⟩
  rw [bracketForm, bracketForm, inflateForm_sum]
  refine (Fintype.sum_bijective (fun j => ⟨blockIndex h j, hj j⟩) ⟨fun j j' e => ?_, fun j => ?_⟩
    _ _ fun j => ?_).symm
  · exact Subtype.ext ((blockIndex h).injective (congrArg Subtype.val e))
  · obtain ⟨i, hi⟩ := (mem_range_blockIndex h (k := j.1)).2
      ⟨(Nat.le_add_right a _).trans j.2.1.le,
        (show (j.1 : ℕ) < _ from j.2.2).trans (Nat.add_lt_add_left b.col.2 a)⟩
    exact ⟨⟨i, (blockIndex h).lt_iff_lt.1 (hi ▸ j.2.1), (blockIndex h).lt_iff_lt.1 (hi ▸ j.2.2)⟩,
      Subtype.ext hi⟩
  · rw [inflateForm, inflateForm, Forms.comap_ext id he, Forms.comap_ext id he,
      Forms.comap_int id he]
    rfl

/-- Inflation commutes with the Chevalley–Eilenberg differential. -/
theorem ce_inflate (m : Finset (Root r ℓ) → S.Point → W) :
    (inflateSpace h S).ce (ρ.comp (blockHom G ℓ h)) (inflateForm h m) =
      inflateForm h (S.ce ρ m) := by
  have he := blockRoot_strictMono (ℓ := ℓ) h
  have huniv : ∀ k : ℕ, (Finset.univ.filter fun b : Root k ℓ =>
      b.copy ∈ (Finset.univ : Finset (Fin ℓ))) = Finset.univ := fun k => by simp
  rw [ce, ce, ceOn, ceOn, inflateForm_sum, huniv, huniv]
  refine (Fintype.sum_of_injective _ (blockRoot h).injective _ _ (fun b hb => ?_)
    fun b => ?_).symm
  · have h₁ : (inflateSpace h S).lieForm (ρ.comp (blockHom G ℓ h)) b (inflateForm h m) = 0 :=
      funext fun T => inflateForm_cases h
        (P := fun _ f => (inflateSpace h S).lie (ρ.comp (blockHom G ℓ h)) b f = 0)
        (fun U => lie_inflate_of_notMem h hb (m U)) (fun _ _ => lie_zero _) T
    rw [h₁, bracketForm, Finset.sum_eq_zero fun j _ => ?_]
    · simp [Forms.ext]
    · rw [inflateForm, Forms.int_comap_of_notMem _ hb]
      simp [Forms.ext]
  · have h₁ : (inflateSpace h S).lieForm (ρ.comp (blockHom G ℓ h)) (blockRoot h b)
        (inflateForm h m) = inflateForm h (S.lieForm ρ b m) := funext fun T => by
      by_cases hT : ∃ U : Finset (Root r ℓ), T = U.map (blockRoot h)
      · obtain ⟨U, rfl⟩ := hT
        rw [lieForm, inflateForm, inflateForm, Forms.comap_apply_map, Forms.comap_apply_map]
        exact lie_inflate h b (m U)
      · push Not at hT
        rw [lieForm, inflateForm, inflateForm, Forms.comap_apply_of_forall_ne _ _ hT,
          Forms.comap_apply_of_forall_ne _ _ hT]
        exact lie_zero _
    rw [inflateForm_sub, h₁, bracketForm_inflate]
    exact congrArg (· - _) (Forms.comap_ext id he b _)

/-- Inflation commutes with fields. -/
theorem act_inflate (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (m : Finset (Root r ℓ) → S.Point → W) :
    (inflateSpace h S).act σ σ' (inflateForm h f) (inflateForm h m) =
      inflateForm h (S.act σ σ' f m) :=
  (Forms.comap_mul id (blockRoot_strictMono h) _ _ f m).symm

theorem isHomogeneous_inflate {ρ' : Representation ℂ (EquivGroup G r ℓ) W'} {σ : W →ₗ[ℂ] W}
    {σ' : W' →ₗ[ℂ] W'} {p : ℤ} {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    (inflateSpace h S).IsHomogeneous (ρ.comp (blockHom G ℓ h)) σ (ρ'.comp (blockHom G ℓ h)) σ' p
      (inflateForm h f) where
  regular T w := inflateForm_cases h (W := W →ₗ[ℂ] W')
    (P := fun _ f => (fun z => f z w) ∈ regularMaps S.ring W') (fun U => hf.regular U w)
    (fun _ _ => Submodule.zero_mem _) T
  parity T z w := inflateForm_cases h (W := W →ₗ[ℂ] W')
    (P := fun T f => σ' (f z w) = (-1 : ℂ) ^ (p + T.card) • f z (σ w))
    (fun U => by
      rw [Finset.card_map]
      exact hf.parity U _ w) (fun _ _ => by simp) T
  equivariant s T z w := inflateForm_cases h (W := W →ₗ[ℂ] W')
    (P := fun T f => f (blockHom G ℓ h (strongIncl G n ℓ s) • z)
      (ρ.comp (blockHom G ℓ h) (strongIncl G n ℓ s) w) = ((monomialWeight G T s : ℂ) *
        (s.2.2.2 : ℂ) ^ p) • ρ'.comp (blockHom G ℓ h) (strongIncl G n ℓ s) (f z w))
    (fun U => by
      simp only [monomialWeight_blockRoot, blockHom_strongIncl, MonoidHom.coe_comp,
        Function.comp_apply]
      exact hf.equivariant (blockStrong G ℓ h s) U _ w) (fun _ _ => by simp) T

theorem totalOp_inflate (σ : W →ₗ[ℂ] W) (d : S.Field W W) (m : Finset (Root r ℓ) → S.Point → W) :
    (inflateSpace h S).totalOp (ρ.comp (blockHom G ℓ h)) σ (inflateForm h d) (inflateForm h m) =
      inflateForm h (S.totalOp ρ σ d m) := by
  rw [totalOp, totalOp, ce_inflate, act_inflate]
  exact (inflateForm_add h _ _).symm

/-! ### Factorizations -/

variable {F : S.Point → ℂ}

theorem inflateForm_potentialMul (m : Finset (Root r ℓ) → S.Point → W) :
    inflateForm h (S.potentialMul F m) = (inflateSpace h S).potentialMul F (inflateForm h m) := by
  funext T z
  by_cases hT : ∃ U : Finset (Root r ℓ), T = U.map (blockRoot h)
  · obtain ⟨U, rfl⟩ := hT
    rw [potentialMul, inflateForm, inflateForm, Forms.comap_apply_map, Forms.comap_apply_map]
    rfl
  · push Not at hT
    rw [potentialMul, inflateForm, inflateForm, Forms.comap_apply_of_forall_ne _ _ hT,
      Forms.comap_apply_of_forall_ne _ _ hT]
    simp

theorem total_total_inflate (X : MixedFactorization S F)
    (m : Finset (Root n ℓ) → S.Point → X.carrier) (hm : m ∈ (inflateSpace h S).cochains X.carrier) :
    (inflateSpace h S).totalOp (X.rep.comp (blockHom G ℓ h)) X.sign (inflateForm h X.diff)
      ((inflateSpace h S).totalOp (X.rep.comp (blockHom G ℓ h)) X.sign (inflateForm h X.diff) m) =
        (inflateSpace h S).potentialMul F m :=
  EquivariantFactorization.total_total_of_const (isRationalRep_comp_blockHom h X.rational)
    X.sign_sign (isHomogeneous_inflate h X.homogeneous).regular
    (isHomogeneous_inflate h X.homogeneous).parity (fun v => by
      have hv := const_mem_cochains (S := S) v
      rw [← inflateForm_single_empty h v, totalOp_inflate, totalOp_inflate, X.total_total _ hv,
        inflateForm_potentialMul]) m hm

/-- A factorization for the block as one for `n` strands. -/
def inflateObj (X : MixedFactorization S F) : MixedFactorization (inflateSpace h S) F where
  carrier := X.carrier
  rep := X.rep.comp (blockHom G ℓ h)
  rational := isRationalRep_comp_blockHom h X.rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep g w := X.sign_rep _ w
  diff := inflateForm h X.diff
  homogeneous := isHomogeneous_inflate h X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hraise⟩ := X.filtered
    exact ⟨N, Φ, h0, hN, hanti, fun k g w hw => hrep k _ w hw, hsign, fun T hT z k w hw =>
      inflateForm_cases h (W := X.carrier →ₗ[ℂ] X.carrier)
        (P := fun T f => T ≠ ∅ → f z w ∈ Φ (k + 1))
        (fun U hU => hraise U (fun e => hU (by rw [e, Finset.map_empty])) _ k w hw)
        (fun _ _ _ => Submodule.zero_mem _) T hT⟩
  total_total := total_total_inflate h X

theorem comm_inflate {X Y : MixedFactorization S F} (f : X ⟶ Y)
    (m : Finset (Root n ℓ) → S.Point → X.carrier)
    (hm : m ∈ (inflateSpace h S).cochains X.carrier) :
    (inflateSpace h S).act X.sign Y.sign (inflateForm h f.field)
        ((inflateSpace h S).totalOp (X.rep.comp (blockHom G ℓ h)) X.sign (inflateForm h X.diff) m) =
      (inflateSpace h S).totalOp (Y.rep.comp (blockHom G ℓ h)) Y.sign (inflateForm h Y.diff)
        ((inflateSpace h S).act X.sign Y.sign (inflateForm h f.field) m) :=
  EquivariantFactorization.comm_of_const (isRationalRep_comp_blockHom h X.rational)
    (isRationalRep_comp_blockHom h Y.rational) X.sign_sign Y.sign_sign
    (isHomogeneous_inflate h f.homogeneous).regular (isHomogeneous_inflate h f.homogeneous).parity
    (isHomogeneous_inflate h X.homogeneous).parity (isHomogeneous_inflate h Y.homogeneous).parity
    (fun v => by
      rw [← inflateForm_single_empty h v, totalOp_inflate, act_inflate, act_inflate,
        f.comm _ (const_mem_cochains (S := S) v), totalOp_inflate]) m hm

/-- A map for the block as one for `n` strands. -/
def inflateMap {X Y : MixedFactorization S F} (f : X ⟶ Y) : inflateObj h X ⟶ inflateObj h Y where
  field := inflateForm h f.field
  homogeneous := isHomogeneous_inflate h f.homogeneous
  comm := comm_inflate h f

/-- The factorizations for the block as ones for `n` strands. -/
def inflateFactorization : MixedFactorization S F ⥤ MixedFactorization (inflateSpace h S) F where
  obj := inflateObj h
  map f := inflateMap h f
  map_id X := EquivariantFactorization.Hom.ext <| by
    show inflateForm h (S.idField X.carrier) = (inflateSpace h S).idField X.carrier
    rw [idField, inflateForm, Forms.comap_single, Finset.map_empty]
    rfl
  map_comp f g := EquivariantFactorization.Hom.ext
    (Forms.comap_mul id (blockRoot_strictMono h) _ _ g.field f.field)

/-- Homotopic maps stay homotopic. -/
theorem homotopic_inflate {X Y : MixedFactorization S F} {f g : X ⟶ Y}
    (e : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic (inflateMap h f) (inflateMap h g) := by
  obtain ⟨k, hk, e⟩ := e
  refine ⟨inflateForm h k, isHomogeneous_inflate h hk, fun m hm => ?_⟩
  have hsub : inflateForm h f.field - inflateForm h g.field =
      inflateForm h (f.field - g.field) := (inflateForm_sub h _ _).symm
  have hfg := (isHomogeneous_inflate h f.homogeneous).add
    (isHomogeneous_inflate h g.homogeneous).neg
  rw [← sub_eq_add_neg, hsub] at hfg
  show (inflateSpace h S).act X.sign Y.sign (inflateForm h f.field - inflateForm h g.field) m = _
  rw [hsub]
  refine EquivariantFactorization.homotopy_of_const (isRationalRep_comp_blockHom h X.rational)
    (isRationalRep_comp_blockHom h Y.rational) X.sign_sign Y.sign_sign hfg.parity
    (isHomogeneous_inflate h hk).regular (isHomogeneous_inflate h hk).parity
    (isHomogeneous_inflate h X.homogeneous).parity (isHomogeneous_inflate h Y.homogeneous).parity
    (fun (v : X.carrier) => ?_) m hm
  show (inflateSpace h S).act X.sign Y.sign (inflateForm h (f.field - g.field))
      (Forms.single ∅ fun _ => v) =
    (inflateSpace h S).totalOp (Y.rep.comp (blockHom G ℓ h)) Y.sign (inflateForm h Y.diff)
        ((inflateSpace h S).act X.sign Y.sign (inflateForm h k) (Forms.single ∅ fun _ => v)) +
      (inflateSpace h S).act X.sign Y.sign (inflateForm h k)
        ((inflateSpace h S).totalOp (X.rep.comp (blockHom G ℓ h)) X.sign (inflateForm h X.diff)
          (Forms.single ∅ fun _ => v))
  rw [← inflateForm_single_empty h v, totalOp_inflate, act_inflate, act_inflate, act_inflate,
    totalOp_inflate, e _ (const_mem_cochains (S := S) v)]
  exact inflateForm_add h _ _

/-- The factorizations for the block as ones for `n` strands, up to homotopy.  The group acts
through its projection to that of the block, and the corrections are the same forms. -/
def inflateHomotopy : LargeHomotopyCategory S F (split := false) ⥤
    LargeHomotopyCategory (inflateSpace h S) F (split := false) :=
  CategoryTheory.Quotient.lift _ (inflateFactorization h ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ e => CategoryTheory.Quotient.sound _ (homotopic_inflate h e)

end FurtherTheory
