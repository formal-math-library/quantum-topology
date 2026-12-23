import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Translates
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ShiftedExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Codimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Purity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Restriction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebEquations

/-!
# Generic purity on the quotient stacks of webs

Every closed substack of the quotient stack of a web has a nonempty open part where it is smooth.
There the sections of the constant sheaf with support in it are the constant sheaf on it, with a
twist and a shift.

## Main results

* `WebsterWilliamson.Web.exists_openRestriction_closedPart_iso`
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Let an exact functor `P` commute with a functor `Γ` on complexes. If the image of `Γ L` is the
shift of an object `P M`, then `Γ L` and the shift of `M` have the same image. -/
theorem nonempty_map_iso_shift {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P]
    [PreservesFiniteColimits P] {Γ : Plus A ⥤ Plus A} {Γ' : Plus B ⥤ Plus B}
    (c : Γ ⋙ P.mapDerivedPlus ≅ P.mapDerivedPlus ⋙ Γ') {L M : A} {K : Plus A} {d : ℤ}
    (e : Γ'.obj ((Plus.singleFunctor B 0).obj (P.obj L)) ≅
      ((Plus.singleFunctor B 0).obj (P.obj M))⟦d⟧) (i : K ≅ (Plus.singleFunctor A 0).obj M) :
    Nonempty (P.mapDerivedPlus.obj (Γ.obj ((Plus.singleFunctor A 0).obj L)) ≅
      P.mapDerivedPlus.obj (K⟦d⟧)) :=
  ⟨c.app _ ≪≫ Γ'.mapIso ((singlePlusIso P).app L) ≪≫ e ≪≫ (shiftSingleIso P d M).symm ≪≫
    P.mapDerivedPlus.mapIso ((shiftFunctor _ d).mapIso i.symm)⟩

end FurtherNotions.WebsterWilliamson

namespace WebsterWilliamson

open QuotientStack _root_.FurtherNotions.WebsterWilliamson

namespace Web

variable {N : ℕ} {W : Web N} {k : Type} [Field k] {U V : OpenPart (W.stack k)}

/-- In every open substack that meets the complement of `U` there is a smaller one with a connected
cover, where the complement of `U` is the zero set of some functions with free values. The cover is
an open part of the space. -/
theorem exists_isConnectedCover [Finite W.Vertex] [Finite W.Edge] [PerfectField k]
    (h : ¬ V.1 ≤ U.1) (F : Type) [Field F] [Infinite F] [Algebra k F] :
    ∃ (f : SemiInvariant (W.stack k).spaceStack) (V' : OpenPart (W.stack k))
      (hV : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ f.openPart.1 A,
        (W.stack k).fromSpace.onPoints x ∈ V'.1 A) (r : ℕ)
      (c : Fin r → SemiInvariant (W.stack k).spaceStack), V'.1 ≤ V.1 ∧
        ¬ f.openPart.1 ≤ (openPreimage (W.stack k).fromSpace U).1 ∧
        ((W.stack k).fromSpace.restrict hV).IsConnectedCover F ∧ HaveFreeValues f.openPart ∅ c ∧
          ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ f.openPart.1 A,
            (W.stack k).fromSpace.onPoints x ∈ U.1 A ↔
              Ideal.span (Set.range fun i ↦ (c i).value x) = ⊤ := by
  have := Fintype.ofFinite W.Vertex
  have := Fintype.ofFinite W.Edge
  have hg := W.existsUnique_mapGroup k
  obtain ⟨f, r, c, hc, ⟨L, _, _, x, hx, hfx⟩, hf⟩ := exists_haveFreeValues h
  let f' := W.polynomialFunction k f
  let V' := (translateEquations hg f').openPart
  have hV (A : Type) [CommRing A] [Algebra k A] : ∀ x ∈ f'.openPart.1 A,
      (W.stack k).fromSpace.onPoints x ∈ V'.1 A :=
    fun x hx ↦ mem_openPart_translateEquations hg hx
  refine ⟨f', V', hV, r, fun i ↦ W.polynomialFunction k (c i),
    openPart_translateEquations_le fun K _ _ x hx ↦ (hf K x (isUnit_iff_ne_zero.2 hx)).1,
    fun h ↦ hx (h L _ _ (isUnit_iff_ne_zero.2 hfx)),
    (W.isConnectedCover_fromSpace k F).restrict hV fun A _ _ _ _ y hy P ↦ ?_, hc,
    fun A _ _ x hx ↦ (hf A x hx).2⟩
  obtain ⟨t, ht⟩ := exists_value_smul_notMem hg (F := F)
    (fun _ _ _ _ _ _ ↦ blockSubgroup.exists_productMap_ne_zero W.edge) hy P
  let i := IsScalarTower.toAlgHom k A
    (Localization.Away (f'.value (S := (W.stack k).spaceStack) (t • y)))
  refine ⟨_, ht, mapPoint (S := W.stack k) i (t • y), ?_, (mapGroup (S := W.stack k) i t)⁻¹, ?_⟩
  · exact (awayPoint f' (t • y)).2
  · exact inv_smul_eq_iff.2 (mapPoint_smul (S := W.stack k) i t y)

/-- Let an irreducible closed substack be given on an open part of the space by functions with free
values. Then its codimension is at least the number of the functions. -/
theorem add_le_natCard_of_haveFreeValues [Fintype W.Vertex] [Finite W.Edge]
    (hU : Adic.IsIrreducibleComplement U) {d : ℕ} (hd : Adic.IsComplementDim U d)
    {f : SemiInvariant (W.stack k).spaceStack} {r : ℕ}
    {c : Fin r → SemiInvariant (W.stack k).spaceStack} (hc : HaveFreeValues f.openPart ∅ c)
    (hf : ¬ f.openPart.1 ≤ (openPreimage (W.stack k).fromSpace U).1)
    (h : ∀ (L : Type) [Field L] [Algebra k L], ∀ x ∈ f.openPart.1 L,
      (W.stack k).fromSpace.onPoints x ∉ U.1 L → ∀ i, (c i).value x = 0) :
    d + r ≤ Nat.card (blockSubgroup.Place W.vertex) := by
  have := Fintype.ofFinite W.Edge
  have hx (B : Type) [CommRing B] [Algebra k B] (y : (W.stack k).spaceStack.Points B) :=
    W.existsUnique_mapPoint y
  obtain ⟨L, _, _, g, hg, hg', hdg⟩ := exists_mem_le_trdeg_range (T := (W.stack k).spaceStack) hx
    (isIrreducibleComplement_openPreimage_fromSpace (W.existsUnique_mapGroup k)
      (W.hasConnectedGroup k) hU) hd hf
  exact_mod_cast (add_le_add_left hdg _).trans
    (hc.trdeg_range_add_le_natCard hx g hg (h L _ hg hg'))

/-- **Generic purity** on the quotient stack of a web. In every open substack that meets the
complement of `U` there is a smaller one, where the sections of the constant sheaf with support in
the complement of `U` are the constant sheaf on the complement, with a twist and a shift. These are
at most the codimension, if the complement is irreducible. -/
theorem exists_openRestriction_closedPart_iso [Finite W.Vertex] [Finite W.Edge] [Fintype k]
    (h : ¬ V.1 ≤ U.1) (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ}
    (hq : (q : O) = Nat.card k) :
    ∃ (V' : OpenPart (W.stack k)) (r : ℕ), V'.1 ≤ V.1 ∧ ¬ V'.1 ≤ U.1 ∧
      (∀ d, Adic.IsIrreducibleComplement U → Adic.IsComplementDim U d →
        d + r ≤ Nat.card (blockSubgroup.Place W.vertex)) ∧ ∀ u : Oˣ,
      Nonempty ((openRestriction F O V').mapDerivedPlus.obj ((Charts.closedPart F O U
        true).obj ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅))) ≅
        (openRestriction F O V').mapDerivedPlus.obj (((Charts.closedPart F O U false).obj
          ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
            (scalarAut _ (q ^ r * u)) ∅)))⟦(0 - 2 * r : ℤ)⟧)) := by
  have := IsAlgClosed.instInfinite (K := F)
  have := Fintype.ofFinite W.Vertex
  obtain ⟨f, V', hV, r, c, hV₁, hV₂, hφ, hc, hf⟩ := exists_isConnectedCover h F
  let T := Weil.openSubstack f.openPart
  have (A : Type) [CommRing A] [Algebra k A] : Subsingleton (T.Group A) :=
    inferInstanceAs (Subsingleton ((W.stack k).spaceStack.Group A))
  let c' (i : Fin r) : SemiInvariant T := (c i).restrict f.openPart
  have hc' (V₀ : OpenPart T) : HaveFreeValues V₀ ∅ c' := by
    intro A _ _ I hI x _ _ v hv
    obtain ⟨y, hy, -, hyv⟩ := hc hI x.1 x.2 (fun _ h ↦ h.elim) v hv
    exact ⟨⟨y, OpenPart.of_quotient ⟨2, hI⟩ (hy ▸ x.2)⟩, Subtype.ext hy, fun _ h ↦ h.elim, hyv⟩
  have h₁ : ((W.stack k).fromSpace.restrict hV).IsComplement (V'.restrict U) (Set.range c') :=
    fun A _ _ x ↦ (hf A x.1 x.2).trans (by rw [← Set.range_comp]; rfl)
  have h₂ : ((W.stack k).fromSpace.restrict hV).IsComplement (V'.restrict U)
      (∅ ∪ Set.range c') := by
    rwa [Set.empty_union]
  let ψ : Map T (W.stack k) := V'.inclusion.comp ((W.stack k).fromSpace.restrict hV)
  have hψ : ψ.IsSmooth := Map.IsSmooth.comp V'.isSmooth_inclusion hφ.isSmooth
  refine ⟨V', Nat.card (Fin r), hV₁, fun h ↦ hV₂ fun A _ _ x hx ↦ h _ _ _ (hV A x hx),
    fun d hU hd ↦ ?_, fun u ↦ ?_⟩
  · rw [Nat.card_fin]
    exact add_le_natCard_of_haveFreeValues hU hd hc hV₂ fun L _ _ x hx hx' i ↦ by
      have h := (Ideal.eq_bot_or_top _).resolve_right fun h ↦ hx' ((hf L x hx).2 h)
      exact Ideal.span_eq_bot.1 h _ ⟨i, rfl⟩
  obtain ⟨e₁⟩ := nonempty_inverseImage_openRestriction_iso hφ.isSmooth hψ rfl
    (locallyConstantSheaf (S := W.stack k) F (adicQuotients ℓ O) (scalarAut _ u) ∅)
  obtain ⟨e₂⟩ := nonempty_inverseImage_openRestriction_iso hφ.isSmooth hψ rfl
    (closedPartObj (Charts.openSubstack_of_hom F U) (locallyConstantSheaf (S := W.stack k) F
      (adicQuotients ℓ O) (scalarAut _ (q ^ Nat.card (Fin r) * u)) ∅))
  let p := locallyConstantPullback hψ (Z := ∅) (Z' := ∅) (F := F) (fun _ h ↦ h.elim)
    (adicQuotients ℓ O) (scalarAut _ u)
  have : IsIso p := isIso_locallyConstantPullback _ _ _ (Set.empty_subset _)
  obtain ⟨e₃⟩ := nonempty_inverseImage_closedPartObj_iso (F := F) hψ (adicQuotients ℓ O)
    (scalarAut _ (q ^ Nat.card (Fin r) * u)) (U := U) (Z := ∅ ∪ Set.range c')
      fun p ↦ h₂ p.ring p.point
  obtain ⟨a⟩ := nonempty_closedPart_iso_shift hφ hc' h₁ h₂ hq u (e₁ ≪≫ asIso p) (e₂ ≪≫ e₃)
  obtain ⟨b⟩ := nonempty_closedPart_single_iso
    (isOpenQuotient_toClosedPart (Charts.openSubstack_of_hom F U) (locallyConstantSheaf
      (S := W.stack k) F (adicQuotients ℓ O) (scalarAut _ (q ^ Nat.card (Fin r) * u)) ∅))
  obtain ⟨d⟩ := nonempty_closedPart_openRestriction_iso F O V' U
  exact nonempty_map_iso_shift (openRestriction F O V') d a b

end Web

end WebsterWilliamson
