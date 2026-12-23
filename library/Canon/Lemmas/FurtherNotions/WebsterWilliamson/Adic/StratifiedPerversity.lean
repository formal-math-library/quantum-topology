import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FiniteDimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LisseParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerversityConditions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SmoothParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceComponents
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Stratifications

/-!
# Perverse complexes and stratifications

Beilinson, Bernstein and Deligne define the perverse `t`-structure by stratifications. On every
stratum there is a condition on the inverse image of a complex and one on its sections with support,
and the stratifications become finer and finer. A complex on the quotient of a variety is perverse
if and only if the complex on the variety lies in the heart of this `t`-structure.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsPerverseOn`: the two conditions on a stratum.
* `FurtherNotions.WebsterWilliamson.IsInPerverseHeart`: the heart of the perverse `t`-structure.

## Main results

* `FurtherNotions.WebsterWilliamson.isPerverse_iff_isInPerverseHeart`: complexes with a lattice.
* `FurtherNotions.WebsterWilliamson.isPerverse_iff_exists_isInPerverseHeart`: all complexes.
-/

open AlgebraicGeometry CategoryTheory DerivedCategory Idempotents Limits Set TopologicalSpace
open WebsterWilliamson QuotientStack Adic

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [CommRing k] {S : QuotientStack k} {X Y : Over (Spec (.of k))}

/-- Two schemes that represent the space of a quotient stack are isomorphic. -/
theorem nonempty_over_iso (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)
    (i : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj Y) : Nonempty (X ≅ Y) := by
  obtain ⟨f, hf⟩ := exists_over_hom (e.symm ≪≫ i).hom
  obtain ⟨g, hg⟩ := exists_over_hom (i.symm ≪≫ e).hom
  exact ⟨f, g,
    over_hom_ext fun A t ↦ by
      rw [← Category.assoc, hf, hg, Category.comp_id]
      exact congr($((e.symm ≪≫ i).hom_inv_id_app A) t),
    over_hom_ext fun A t ↦ by
      rw [← Category.assoc, hg, hf, Category.comp_id]
      exact congr($((e.symm ≪≫ i).inv_hom_id_app A) t)⟩

end

section

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic] {X : Over (Spec (.of k))}
  (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

include e

/-- A scheme that represents the space of an algebraic quotient stack is of finite type. -/
theorem locallyOfFiniteType_hom : LocallyOfFiniteType X.hom := by
  obtain ⟨Y, hY, -, -, ⟨i⟩⟩ := IsAlgebraic.exists_space (S := S)
  obtain ⟨j⟩ := nonempty_over_iso e i
  have : IsIso j.hom.left := inferInstanceAs (IsIso ((Over.forget _).map j.hom))
  rw [← Over.w j.hom]
  infer_instance

/-- A scheme that represents the space of an algebraic quotient stack is Noetherian. -/
theorem noetherianSpace_left : NoetherianSpace X.left := by
  obtain ⟨Y, hY, hY', -, ⟨i⟩⟩ := IsAlgebraic.exists_space (S := S)
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := (quasiCompact_iff_compactSpace Y.hom).1 hY'
  have : IsNoetherian Y.left := { }
  obtain ⟨j⟩ := nonempty_over_iso e i
  let φ : X.left ≃ₜ Y.left := Scheme.homeoOfIso ((Over.forget _).mapIso j)
  exact φ.isInducing.noetherianSpace

variable [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (S.Group A)]
  {p : OpenPart S → OpenPart S → ℕ → Prop} {q : Set X.left → Prop}

/-- Let a property of subsets hold on all small open parts of every irreducible closed subset. A
condition holds on a nonempty open part of every irreducible closed subvariety if and only if every
stratification has a finer one whose strata have the property and satisfy the condition. -/
theorem forall_exists_iff_forall_isStratification
    (hp : ∀ U V V' d, V'.1 ≤ V.1 → p U V d → p U V' d)
    (hq : ∀ Z : Set X.left, IsClosed Z → IsIrreducible Z → ∃ W, IsOpen W ∧ (Z ∩ W).Nonempty ∧
      ∀ W' ⊆ W, IsOpen W' → q (Z ∩ W')) :
    (∀ (U : OpenPart S) (d : ℕ), IsIrreducibleComplement U → IsComplementDim U d →
      ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ p U V d) ↔
      ∀ P : Set (Set X.left), IsStratification P → ∃ Q, IsStratification Q ∧
        (∀ s ∈ Q, ∃ t ∈ P, s ⊆ t) ∧ ∀ s ∈ Q, (IsIrreducible s ∧ q s) ∧
          ∃ (U V : OpenPart S) (d : ℕ), complement U e = closure s ∧
            closure s \ complement V e = s ∧ IsComplementDim U d ∧ p U V d := by
  have := noetherianSpace_left e
  refine ⟨fun h P hP ↦ (hP.exists_finer fun Z hZ hZ' ↦ ?_).imp fun Q ↦ And.imp_right
    (And.imp_right fun h s hs ↦ and_assoc.2 (h s hs)), fun h U d hU hd ↦ ?_⟩
  · obtain ⟨U, rfl⟩ := exists_complement_eq e hZ
    have hU := (isIrreducibleComplement_iff e).2 hZ'
    obtain ⟨d, hd⟩ := exists_isComplementDim_of_ne_top hU.1
    obtain ⟨V, hV, hpV⟩ := h U d hU hd
    obtain ⟨W₀, hW₀, hZW₀, hq⟩ := hq _ hZ hZ'
    rw [openPart_le_iff e, not_subset] at hV
    have hV' := (isClosed_complement (U := V) e).isOpen_compl
    refine ⟨(complement V e)ᶜ ∩ W₀, hV'.inter hW₀, hZ'.2 _ _ hV' hW₀ hV hZW₀,
      fun W hWV hW hZW ↦ ⟨hq W (hWV.trans inter_subset_right) hW, ?_⟩⟩
    obtain ⟨V', hV'⟩ := exists_complement_eq e hW.isClosed_compl
    have hcl : closure (complement U e ∩ W) = complement U e :=
      (closure_minimal inter_subset_left hZ).antisymm
        (subset_closure_inter_of_isPreirreducible_of_isOpen hZ'.2 hW hZW)
    refine ⟨U, V', d, hcl.symm, by rw [hcl, hV', sdiff_compl], hd, hp _ _ _ _ ?_ hpV⟩
    rw [openPart_le_iff e, hV']
    exact subset_compl_comm.1 (hWV.trans inter_subset_left)
  · have hU' := (isIrreducibleComplement_iff e).1 hU
    obtain ⟨P, hP, -, hPU⟩ := exists_isStratification (X := X.left) (p := fun _ ↦ True)
      (fun Z _ hZ ↦ ⟨univ, isOpen_univ, by simpa using hZ.1, fun _ _ _ _ ↦ trivial⟩)
      (finite_singleton (complement U e)) (by simpa using isClosed_complement e)
    obtain ⟨Q, hQ, hQP, hpQ⟩ := h P hP
    have hf : ({s ∈ Q | s ⊆ complement U e}).Finite := hQ.finite.subset (sep_subset _ _)
    obtain ⟨t, ht, hUt⟩ := isIrreducible_iff_sUnion_isClosed.1 hU' (hf.image closure).toFinset
      (fun _ h ↦ by
        obtain ⟨s, -, rfl⟩ := (hf.image closure).mem_toFinset.1 h
        exact isClosed_closure) fun x hx ↦ by
          obtain ⟨s, hs, hxs⟩ := hQ.exists_mem x
          obtain ⟨t, ht, hst⟩ := hQP s hs
          exact ⟨_, (hf.image closure).mem_toFinset.2
            ⟨s, ⟨hs, hst.trans (hPU _ rfl t ht ⟨x, hst hxs, hx⟩)⟩, rfl⟩, subset_closure hxs⟩
    obtain ⟨s, ⟨hs, hsU⟩, rfl⟩ := (hf.image closure).mem_toFinset.1 ht
    obtain ⟨⟨⟨⟨x, hx⟩, -⟩, -⟩, U', V, d', h', hV, ⟨Y', i', hd'⟩, hpV⟩ := hpQ s hs
    have hcl := h'.trans ((closure_minimal hsU (isClosed_complement e)).antisymm hUt)
    obtain rfl : U' = U := Subtype.ext (le_antisymm ((openPart_le_iff e).2 hcl.ge)
      ((openPart_le_iff e).2 hcl.le))
    obtain ⟨Y, i, hd⟩ := hd
    obtain rfl : d' = d := by
      exact_mod_cast hd'.symm.trans ((topologicalKrullDim_complement_eq U' i' i).trans hd)
    exact ⟨V, fun h ↦ (hV.ge hx).2 ((openPart_le_iff e).1 h (h'.ge (hV.ge hx).1)), hpV⟩

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section

variable {X : Over (Spec (.of k))} (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)
  (L : (constructibleComplex S F E).FullSubcategory)

/-- The conditions of the perverse `t`-structure on a stratum, an open part of its closure. -/
def IsPerverseOn (s : Set X.left) : Prop :=
  ∃ (U V : OpenPart S) (d : ℕ), complement U e = closure s ∧ closure s \ complement V e = s ∧
    IsComplementDim U d ∧ HasPerverseConditions L U V d

/-- The strata for the complex `L`: the smooth irreducible parts of the variety `X` where all
cohomology sheaves of `L` are locally constant. -/
def IsStratum (s : Set X.left) : Prop :=
  IsIrreducible s ∧ IsSmoothPart X.hom s ∧ IsLisseOn e L s

/-- The complex `L` lies in the heart of the perverse `t`-structure on the variety `X`, which is the
limit of the `t`-structures that finer and finer stratifications define: every stratification has a
finer one with strata for `L` where `L` satisfies the conditions. Beilinson, Bernstein and Deligne
show that one stratification is enough, if the cohomology of `i^* L` and `i^! L` is locally constant
for the inclusions `i` of its strata. This is not proved here.

See more: bbd-faisceaux-pervers p.74
See more: bbd-faisceaux-pervers p.71
See more: bbd-faisceaux-pervers p.70
Convention: the strata are irreducible, and nothing is asked of the direct images from them; every stratification has finer ones of both kinds. -/
def IsInPerverseHeart : Prop :=
  ∀ P : Set (Set X.left), IsStratification P → ∃ Q, IsStratification Q ∧
    (∀ s ∈ Q, ∃ t ∈ P, s ⊆ t) ∧ ∀ s ∈ Q, IsStratum e L s ∧ IsPerverseOn e L s

end

variable {L : (constructibleComplex S F E).FullSubcategory} {X : Over (Spec (.of k))}
  (e : S.spaceStack.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

/-- **A complex on the quotient of a variety is perverse if and only if the complex on the variety
lies in the heart of the perverse `t`-structure** of Beilinson, Bernstein and Deligne. -/
theorem isPerverse_iff_isInPerverseHeart :
    IsPerverse ((ofLattice S F E).obj L) ↔ IsInPerverseHeart e ((forgetGroup S F E).obj L) := by
  have := locallyOfFiniteType_hom e
  refine isPerverse_iff_isBBDPerverse.trans
    (forall_exists_iff_forall_isStratification (p := HasPerverseConditions _) e
      (fun _ _ _ _ hV h ↦ h.of_le hV) fun Z hZ hZ' ↦ ?_)
  obtain ⟨W, hW, hZW, hs⟩ := exists_isSmoothPart X.hom hZ hZ'
  obtain ⟨W', hW', hZW', hl⟩ := exists_isLisseOn e ((forgetGroup S F E).obj L) hZ hZ'
  exact ⟨W ∩ W', hW.inter hW', hZ'.2 _ _ hW hW' hZW hZW', fun O hO hO' ↦
    ⟨hs O (hO.trans inter_subset_left) hO', hl O (hO.trans inter_subset_right) hO'⟩⟩

/-- A complex with coefficients in the algebraic closure is perverse if and only if it is a direct
summand of one with a lattice that lies in this heart. -/
theorem isPerverse_iff_exists_isInPerverseHeart {K : RationalComplex S F E} :
    IsPerverse K ↔ ∃ L, IsInPerverseHeart e ((forgetGroup S F E).obj L) ∧
      Nonempty (Retract K ((ofLattice S F E).obj L)) :=
  ⟨fun ⟨_, ⟨L, hL, ⟨i⟩⟩, ⟨r⟩⟩ ↦ ⟨L, (isPerverse_iff_isInPerverseHeart e).1
    (ObjectProperty.le_retractClosure _ _ ⟨L, hL, ⟨.refl _⟩⟩), ⟨r.trans (.ofIso i.symm)⟩⟩,
    fun ⟨_, hL, ⟨r⟩⟩ ↦ (ObjectProperty.retractClosure _).prop_of_retract r
      ((isPerverse_iff_isInPerverseHeart e).2 hL)⟩

end

end FurtherNotions.WebsterWilliamson
