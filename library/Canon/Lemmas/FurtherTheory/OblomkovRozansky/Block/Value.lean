/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Adjoints
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationRow

/-!
# The value of the push-forward from a block

The left adjoint of the restriction to the points where `g` is upper triangular but for a block
takes a Koszul factorization to one with more rows: their equations are the entries of `g` below the
diagonal outside the block.

## Main results

* `FurtherTheory.exists_leftAdjoint_value`: the value.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

section General

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι]

/-- The rows of a presentation can be numbered in another way. -/
theorem KoszulPresentation.reindex {a b : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {X : MixedFactorization S F} (P : KoszulPresentation a b (weightAction χ) X) {κ : Type}
    [Fintype κ] (e : ι ≃ κ) : Nonempty (KoszulPresentation (fun k => a (e.symm k))
      (fun k => b (e.symm k)) (weightAction fun k => χ (e.symm k)) X) := by
  let c := (LinearMap.funLeft ℂ ℂ e).prodMap (LinearMap.funLeft ℂ ℂ e)
  have hc : ∀ x y : ι → ℂ, c (fun k => x (e.symm k), fun k => y (e.symm k)) = (x, y) := fun x y =>
    Prod.ext (funext fun k => by simp [c]) (funext fun k => by simp [c])
  refine nonempty_koszulPresentation_of_pair (γ := P.pair ∘ₗ c) (fun u v => ?_) (x := P.gens 1)
    (by simp) (fun v => (P.exists_smul_eq_iff v).trans ⟨fun h y => h _, fun h y => ?_⟩)
      (fun h u v => ?_) (fun h => ?_) (fun u v => ?_) ?_ fun z v => ?_
  · exact (P.pair_pair _ v).trans (congrArg (· • v) (e.sum_comp fun k => u.1 k * u.2 k))
  · rw [← hc 0 y]
    exact h _
  · exact (P.rep_pair h _ v).trans (congrArg (P.pair · (X.rep h v))
      (Prod.ext (funext fun k => by simp [weightAction, c]) rfl))
  · rw [P.rep_gens, map_one]
  · refine (P.sign_pair _ v).trans ?_
    rw [← LinearMap.neg_apply, ← map_neg]
    exact congrArg (P.pair · (X.sign v)) (Prod.ext rfl neg_zero)
  · rw [P.sign_gens, map_one]
  · rw [P.diff_eq_pair, ← hc]
    rfl

variable {V : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus V)]
  (hV : ∀ z, z ∈ V)

/-- The presentation does not change under the identification with the space of all points. -/
def KoszulPresentation.whole {M : MixedFactorization (S.restrictSpace V) fun z => F z.1}
    {a b : ι → (S.restrictSpace V).Point → ℂ} {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (P : KoszulPresentation a b ρ M) :
    KoszulPresentation (fun k z => a k ⟨z, hV z⟩) (fun k z => b k ⟨z, hV z⟩) ρ
      ((toWhole S hV).pullbackObj M) :=
  .ofDiff P.gens (fun h v => (congrArg (fun g => M.rep g (P.gens v))
    (restrictHom_copies (toWhole S hV) h)).trans (P.rep_gens h v)) P.sign_gens fun z v =>
      (congrArg (fun k : M.carrier →ₗ[ℂ] M.carrier => k (P.gens v))
        (comap_apply (toWhole S hV) M.diff ∅ z)).trans (P.diff_gens _ v)

/-- A left adjoint of the restriction to the zeros of an equation takes a factorization to the
push-forward of its twist by the line of the equation. -/
theorem Equation.exists_leftAdjoint (E : Equation Z S) (hF : F ∈ S.ring)
    (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) :
    ∃ L : LargeHomotopyCategory Z (fun z => F (E.toFun z)) (split := false) ⥤
      LargeHomotopyCategory S F (split := false),
      Nonempty (L ⊣ E.incl.pullbackHomotopy) ∧ ∀ M, Nonempty
        (L.obj ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj M) ≅
          (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj (E.koszul
            ((shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj M)) hF hF')) := by
  obtain ⟨J, ⟨aJ⟩, ⟨b⟩⟩ := E.exists_adjoints hF hF'
  let T := twistEquivalence (fun z => F (E.toFun z)) E.twist_mem E.line.regular 1
  have b' : J ⊣ E.incl.pullbackHomotopy ⋙ T.functor := b
  exact ⟨T.functor ⋙ J, ⟨(T.toAdjunction.comp b').ofNatIsoRight (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ T.unitIso.symm ≪≫ Functor.rightUnitor _)⟩, fun M =>
      E.nonempty_rightAdjoint_iso ((shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj M))
        hF hF' aJ⟩

end General

variable {n : ℕ}

/-- The torus multiplies an entry of `g` below the diagonal by a diagonal entry of the first Borel
subgroup and divides it by one of the second. -/
theorem hasWeight_lowerG (a : Root n 1) :
    (reducedSpace n).HasWeight ((lowerCharacter a).comp (strongIncl Unit n 2)) (lowerG a) :=
  fun s z => by
    show (((strongIncl Unit n 2 s).2.1 0 : GL (Fin n) ℂ) * ReducedPoint.g z *
      (((strongIncl Unit n 2 s).2.1 1)⁻¹ : borelSubgroup n)).val a.col a.row = _
    simp [strongIncl, lowerCharacter, copyEntry, ← map_inv, lowerG, mul_right_comm]

/-- The entry opposite to `a` is not zero where the others vanish. -/
theorem exists_lowerG_ne_zero {A : Finset (Root n 1)} (hA : IsWideClosed A) {a : Root n 1}
    (ha : a ∉ A) : ∃ z : (lowerSpace A hA).Point, lowerG a z.1 ≠ 0 := by
  refine ⟨⟨.mk 0 (GeneralLinearGroup.mkOfDetNeZero (transvection a.col a.row 1)
    (by simp [det_transvection_of_ne _ _ a.row_lt_col.ne'])) 0 (by simp) (by simp),
      fun b hb => ?_⟩, ?_⟩
  · show transvection a.col a.row (1 : ℂ) b.col b.row = 0
    simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne b.row_lt_col.ne', zero_add]
    exact single_apply_of_ne _ _ _ _ _ fun h =>
      ha (Root.ext (Subsingleton.elim _ _) h.2 h.1 ▸ hb)
  · show transvection a.col a.row (1 : ℂ) a.col a.row ≠ 0
    simp [transvection, Matrix.one_apply_ne a.row_lt_col.ne']

section Step

variable {A : Finset (Root n 1)} {hA : IsWideClosed A} {a : Root n 1} (ha : a ∈ A)
  (hB : IsWideClosed (A.erase a))
include ha

/-- Functions that are independent where one more entry vanishes are so together with that entry. -/
theorem linearIndependent_lowerG {κ : Type} {f : κ → (reducedSpace n).ring}
    (hf : LinearIndependent ℂ fun j (z : (lowerSpace A hA).Point) => (f j).1 z.1) :
    LinearIndependent ℂ fun (j : Option κ) (z : (lowerSpace (A.erase a) hB).Point) =>
      (j.elim ⟨lowerG a, g_mem_reducedRing _ _⟩ f).1 z.1 := by
  let res := LinearMap.funLeft ℂ ℂ (lowerIncl A hA hB)
  have h : LinearIndependent ℂ (res ∘ fun j z => (f j).1 z.1) := hf
  refine linearIndependent_option.2 ⟨h.of_comp res, fun hu => ?_⟩
  obtain ⟨z, hz⟩ := exists_lowerG_ne_zero hB (Finset.notMem_erase a A)
  exact hz (congrFun (Submodule.disjoint_def.1 (Submodule.range_ker_disjoint h) _ hu
    (funext fun z => z.2 a ha)) z)

end Step

/-- The restriction to the points where some entries vanish has a left adjoint, and it adds the rows
of these entries to a Koszul factorization. -/
theorem exists_leftAdjoint_rows (A : Finset (Root n 1)) (hA : IsWideClosed A)
    {V : SubMulAction (EquivGroup Unit n 2) (reducedSpace n).Point}
    [Fact ((reducedSpace n).IsClosedLocus V)] (hV : V = lowerLocus A hA)
    {ι : Type} [Fintype ι] {e : ι → Root n 1} (he : Function.Injective e)
    (he' : ∀ b, b ∈ Set.range e ↔ b ∉ A) {α β : ι → ((reducedSpace n).restrictSpace V).Point → ℂ}
    {w : ι → StrongGroup Unit n 2 → ℂˣ} {M : MixedFactorization
      ((reducedSpace n).restrictSpace V) fun z => -reducedPotential n z.1}
    (P : KoszulPresentation α β (weightAction w) M) {κ : Type} (f : κ → (reducedSpace n).ring)
    (hf : ∀ j, ∃ θ, (reducedSpace n).HasWeight θ (f j).1)
    (hind : LinearIndependent ℂ
      fun j (z : ((reducedSpace n).restrictSpace V).Point) => (f j).1 z.1) :
    ∃ L : LargeHomotopyCategory ((reducedSpace n).restrictSpace V)
        (fun z => -reducedPotential n z.1) (split := false) ⥤
          LargeHomotopyCategory (split := false) (reducedSpace n) fun z => -reducedPotential n z,
      Nonempty (L ⊣ ((reducedSpace n).inclusion V).pullbackHomotopy) ∧
      ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
        (α' β' : Root n 1 → ReducedPoint n → ℂ) (w' : Root n 1 → StrongGroup Unit n 2 → ℂˣ),
        Nonempty (L.obj ((CategoryTheory.Quotient.functor _).obj M) ≅
          (CategoryTheory.Quotient.functor _).obj K) ∧
        Nonempty (KoszulPresentation α' β' (weightAction w') K) ∧
        (∀ l ∈ A, α' l = lowerG l) ∧
        (∀ j k, (α k = fun z => (f j).1 z.1) → α' (e k) = (f j).1) ∧
        ∀ j k, (β k = fun z => (f j).1 z.1) → β' (e k) = (f j).1 := by
  induction A using Finset.strongInduction generalizing V ι κ with
  | _ A ih =>
    subst hV
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hV : ∀ z, z ∈ lowerLocus (n := n) ∅ hA := fun z a ha => absurd ha (Finset.notMem_empty a)
      let E := Equiv.ofBijective e ⟨he, fun b => (he' b).2 (Finset.notMem_empty b)⟩
      have Q := (KoszulPresentation.whole (F := fun z => -reducedPotential n z) hV P).reindex E
      have hE : ∀ k, E.symm (e k) = k := E.symm_apply_apply
      exact ⟨_, ⟨(wholeEquivalence _ hV fun z => -reducedPotential n z).symm.toAdjunction⟩,
        (toWhole (reducedSpace n) hV).pullbackObj M, _, _, _, ⟨Iso.refl _⟩,
        Q, fun l hl => absurd hl (Finset.notMem_empty l),
        fun j k hk => funext fun z => by simp only [hE, hk], fun j k hk => funext fun z => by
          simp only [hE, hk]⟩
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      let S := lowerSpace (A.erase a) hB
      let i := (reducedSpace n).inclusion (lowerLocus (A.erase a) hB)
      have hi : ∀ b ∈ S.ring, (fun z => b (lowerIncl A hA hB z)) ∈ (lowerSpace A hA).ring := by
        rintro _ ⟨b, hb, rfl⟩
        exact ⟨b, hb, rfl⟩
      let f' : κ → S.ring := fun j => ⟨_, i.regular _ (f j).2⟩
      have hind' : LinearIndependent ℂ fun k =>
          (⟨_, hi _ (f' k).2⟩ : (lowerSpace A hA).ring) :=
        LinearIndependent.of_comp (lowerSpace A hA).ring.val.toLinearMap hind
      obtain ⟨lift, h₁, h₂, h₃⟩ := exists_equivariantLift (lowerIncl A hA hB) hi
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨_, ⟨b, hb, rfl⟩, fun _ => rfl⟩) (fun _ _ => rfl) f'
        (fun k => (hf k).imp fun θ h s z => h s z.1) hind'
      let E := lowerStep ha hB lift h₁ h₂
      have hF : (fun z : S.Point => -reducedPotential n z.1) ∈ S.ring :=
        ⟨_, neg_reducedPotential_mem, rfl⟩
      have hF' : ∀ (h : EquivGroup Unit n 2) (z : S.Point),
          -reducedPotential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * -reducedPotential n z.1 :=
        fun h z => neg_reducedPotential_smul h z.1
      obtain ⟨y, ⟨Q⟩⟩ := E.exists_koszulPresentation_twist hF hF'
        (θ := fun s => (s.2.1 0 a.col * (s.2.1 1 a.row)⁻¹ * s.2.2.2⁻¹)⁻¹)
          (fun h => (inv_inv _).symm) P
      obtain ⟨L₁, ⟨a₁⟩, v₁⟩ := E.exists_leftAdjoint hF hF'
      obtain ⟨v₁⟩ := v₁ M
      have hae : ∀ k, e k ≠ a := fun k h => (he' a).1 ⟨k, h⟩ ha
      obtain ⟨L₂, ⟨a₂⟩, K, α', β', w', ⟨v₂⟩, hK, hl, hα, hβ⟩ := ih _ (Finset.erase_ssubset ha) hB
        rfl (e := fun k : Option ι => k.elim a e)
        (by
          rintro (_ | k) (_ | l) h
          · rfl
          · exact absurd h.symm (hae l)
          · exact absurd h (hae k)
          · exact congrArg some (he h))
        (fun b => by
          have h := he' b
          simp only [Set.mem_range, Option.exists, Option.elim] at h ⊢
          rw [h, Finset.mem_erase, not_and_or, not_not, eq_comm]) Q
        (fun k : Option κ => k.elim ⟨lowerG a, g_mem_reducedRing _ _⟩ f)
        (fun j => j.rec ⟨_, hasWeight_lowerG a⟩ hf)
        (linearIndependent_lowerG ha hB hind)
      have hlift : ∀ j (b : (lowerSpace A hA).ring), (b.1 = fun z => (f j).1 z.1) →
          (lift b).1 = fun z => (f j).1 z.1 := fun j b h =>
        (congrArg (fun b => (lift b).1) (Subtype.ext h)).trans (congrArg Subtype.val (h₃ j))
      refine ⟨L₁ ⋙ L₂, ⟨(a₁.comp a₂).ofNatIsoRight (pullbackHomotopyComp E.incl i)⟩, K, α', β', w',
        ⟨L₂.mapIso v₁ ≪≫ v₂⟩, hK, fun l hlA => ?_, fun j k h => hα (some j) (some k) (hlift j _ h),
          fun j k h => hβ (some j) (some k) (hlift j _ h)⟩
      by_cases h : l = a
      · exact h ▸ hα none none rfl
      · exact hl l (Finset.mem_erase.2 ⟨h, hlA⟩)

variable {a r : ℕ}

/-- The value of a left adjoint of the restriction to the points where `g` is upper triangular but
for a block.  A Koszul factorization gets the entries of `g` below the diagonal outside the block as
new rows, and columns that extend to functions of some weight are extended by these. -/
theorem exists_leftAdjoint_value (h : a + r ≤ n)
    {α β : Root r 1 → (blockSpace a r n).Point → ℂ} {w : Root r 1 → StrongGroup Unit n 2 → ℂˣ}
    {M : MixedFactorization (blockSpace a r n) fun z => -reducedPotential n z.1}
    (P : KoszulPresentation α β (weightAction w) M) {κ : Type} (f : κ → (reducedSpace n).ring)
    (hf : ∀ j, ∃ θ, (reducedSpace n).HasWeight θ (f j).1)
    (hind : LinearIndependent ℂ fun j (z : (blockSpace a r n).Point) => (f j).1 z.1)
    {L : LargeHomotopyCategory (split := false) (blockSpace a r n)
        (fun z => -reducedPotential n z.1) ⥤
      LargeHomotopyCategory (split := false) (reducedSpace n) fun z => -reducedPotential n z}
    (adj : L ⊣ ((reducedSpace n).inclusion (blockLocus a r n)).pullbackHomotopy) :
    ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
      (A B : Root n 1 → ReducedPoint n → ℂ) (w' : Root n 1 → StrongGroup Unit n 2 → ℂˣ),
      Nonempty (L.obj ((CategoryTheory.Quotient.functor _).obj M) ≅
        (CategoryTheory.Quotient.functor _).obj K) ∧
      Nonempty (KoszulPresentation A B (weightAction w') K) ∧
      (∀ l ∉ Set.range (blockRoot h), A l = lowerG l) ∧
      (∀ j k, (α k = fun z => (f j).1 z.1) → A (blockRoot h k) = (f j).1) ∧
      ∀ j k, (β k = fun z => (f j).1 z.1) → B (blockRoot h k) = (f j).1 := by
  have hb := monotone_blockLabel (n := n) a r
  have hr : ∀ b, b ∈ Set.range (blockRoot h) ↔ b ∉ outerRoots (blockLabel a r) := fun b => by
    rw [mem_range_blockRoot, mem_outerRoots_blockLabel, not_not]
  obtain ⟨L', ⟨adj'⟩, K, A, B, w', ⟨v⟩, hK, hA, hB⟩ := exists_leftAdjoint_rows _
    (isWideClosed_outerRoots hb) (lowerLocus_outerRoots hb).symm (blockRoot h).injective hr
      P f hf hind
  exact ⟨K, A, B, w', ⟨(adj.leftAdjointUniq adj').app _ ≪≫ v⟩, hK, fun l hl =>
    hA l (not_not.1 ((hr l).not.1 hl)), hB⟩

end FurtherTheory
