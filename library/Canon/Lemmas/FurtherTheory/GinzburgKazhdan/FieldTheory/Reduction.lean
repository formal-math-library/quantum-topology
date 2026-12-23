/-
Reduction of pairs of factors of a Hamiltonian algebra through the scheme-theoretic zero fibre.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Exists

/-!
# Reductions

For a Hamiltonian algebra `X` of `G^α` and pairs `(i k, j k)` of factors, a reduction of `X` along
the pairs is the algebra of the functions on the scheme-theoretic zero fibre of the diagonal moment
maps of the pairs that the diagonal copies of `G` fix, with the factors `e b` left.  It differs from
`GarsideBaxter.MooreTachikawa.IsContraction` in that nilpotent functions on the fibre are kept.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.IsReduction X i j e Z`: `Z` is the reduction.

## Main results

* `FurtherTheory.GinzburgKazhdan.IsReduction.isomorphic`: reductions are unique.
* `FurtherTheory.GinzburgKazhdan.exists_isReduction`: they exist.
-/

noncomputable section

open RightComodule GarsideBaxter.MooreTachikawa
open HamiltonianAlgebra (isomorphic_iff)

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α α' β β' κ : Type}

/-- The map `π` presents `Z` as the reduction of `X` along the pairs `(i k, j k)`, the factor
`b` of `Z` being the factor `e b` of `X`. -/
structure IsReductionMap (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) (e : β → α)
    (Z : HamiltonianAlgebra fun _ : β ↦ G) (π : pairInvariants X i j →ₐ[ℂ] Z.carrier) : Prop where
  /-- The quotient by the ideal of the pairs. -/
  isInvariantQuotient : IsInvariantQuotient (pairInvariants X i j) (pairIdeal X i j) π
  /-- The bracket of invariants is invariant and descends. -/
  bracket : ∀ x y, ∃ r : pairInvariants X i j,
    (r : X.carrier) = X.poisson.bracket x.1 y.1 ∧ π r = Z.poisson.bracket (π x) (π y)
  /-- The remaining actions preserve invariants and descend. -/
  act : ∀ b g x, ∃ r : pairInvariants X i j,
    (r : X.carrier) = (X.action (e b)).act g x.1 ∧ π r = (Z.action b).act g (π x)
  /-- The remaining comoment maps are invariant and descend. -/
  comoment : ∀ b ξ, ∃ r : pairInvariants X i j,
    (r : X.carrier) = (X.action (e b)).comoment ξ ∧ π r = (Z.action b).comoment ξ

/-- The Hamiltonian algebra `Z` is the reduction of `X` along the pairs `(i k, j k)`, with the
factor `b` of `Z` at the factor `e b` of `X`. -/
def IsReduction (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) (e : β → α)
    (Z : HamiltonianAlgebra fun _ : β ↦ G) : Prop :=
  ∃ π : pairInvariants X i j →ₐ[ℂ] Z.carrier, IsReductionMap X i j e Z π

variable {X : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α} {e : β → α}

/-- Reductions are unique up to isomorphism. -/
theorem IsReduction.isomorphic {Z Z' : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsReduction X i j e Z) (hZ' : IsReduction X i j e Z') : Z.Isomorphic Z' := by
  obtain ⟨π, hπ⟩ := hZ
  obtain ⟨π', hπ'⟩ := hZ'
  obtain ⟨ψ, hψ⟩ := hπ.isInvariantQuotient.exists_algEquiv hπ'.isInvariantQuotient
  refine isomorphic_iff.2 ⟨ψ, fun a b ↦ ?_, fun b g a ↦ ?_, fun b ξ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hπ.isInvariantQuotient.1 a
    obtain ⟨y, rfl⟩ := hπ.isInvariantQuotient.1 b
    obtain ⟨r, hr, hr'⟩ := hπ.bracket x y
    obtain ⟨s, hs, hs'⟩ := hπ'.bracket x y
    rw [← hr', hψ, hψ, hψ, Subtype.ext (hr.trans hs.symm), hs']
  · obtain ⟨x, rfl⟩ := hπ.isInvariantQuotient.1 a
    obtain ⟨r, hr, hr'⟩ := hπ.act b g x
    obtain ⟨s, hs, hs'⟩ := hπ'.act b g x
    rw [← hr', hψ, hψ, Subtype.ext (hr.trans hs.symm), hs']
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment b ξ
    obtain ⟨s, hs, hs'⟩ := hπ'.comoment b ξ
    rw [← hr', hψ, Subtype.ext (hr.trans hs.symm), hs']

/-- A reduction of an isomorphic algebra, up to isomorphism. -/
theorem IsReduction.of_isomorphic {Z Z' : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsReduction X i j e Z) (h : Z.Isomorphic Z') : IsReduction X i j e Z' := by
  obtain ⟨π, hπ⟩ := hZ
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 h
  refine ⟨f.toAlgHom.comp π, ⟨f.surjective.comp hπ.isInvariantQuotient.1, fun x ↦
    (map_eq_zero_iff f f.injective).trans (hπ.isInvariantQuotient.2 x)⟩, fun x y ↦ ?_,
    fun b g x ↦ ?_, fun b ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket x y
    exact ⟨r, hr, (congrArg f hr').trans (hf _ _)⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act b g x
    exact ⟨r, hr, (congrArg f hr').trans (hact _ g _)⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment b ξ
    exact ⟨r, hr, (congrArg f hr').trans (hmom _ ξ)⟩

/-- Reducing a relabelled algebra. -/
theorem isReduction_reindex_iff (σ : α' ≃ α) {i j : κ → α'} {e : β → α'}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} :
    IsReduction (X.reindex σ) i j e Z ↔ IsReduction X (σ ∘ i) (σ ∘ j) (σ ∘ e) Z :=
  ⟨fun ⟨π, h⟩ ↦ ⟨π, ⟨h.1, h.2, h.3, h.4⟩⟩, fun ⟨π, h⟩ ↦ ⟨π, ⟨h.1, h.2, h.3, h.4⟩⟩⟩

/-- Relabelling a reduction. -/
theorem IsReduction.reindex {Z : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsReduction X i j e Z) (τ : β' ≃ β) :
    IsReduction X i j (e ∘ τ) (Z.reindex τ) := by
  obtain ⟨π, h⟩ := hZ
  exact ⟨π, ⟨h.1, h.2, fun b ↦ h.3 (τ b), fun b ↦ h.4 (τ b)⟩⟩

/-- A reduction is one of every isomorphic algebra along the same pairs. -/
theorem IsReduction.of_isomorphic_source {X X' : HamiltonianAlgebra fun _ : α ↦ G}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} {i j : κ → α} {e : β → α}
    (h : IsReduction X i j e Z) (hX : X'.Isomorphic X) : IsReduction X' i j e Z := by
  obtain ⟨f, hf, hfact, hfmom⟩ := isomorphic_iff.1 hX
  obtain ⟨π, hπ⟩ := h
  have hfI : (pairIdeal X' i j).map f.toRingEquiv.toRingHom = pairIdeal X i j := by
    rw [pairIdeal, pairIdeal, Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun v ↦ Ideal.span (Set.range v)) (funext fun p ↦
      (map_add f _ _).trans (congrArg₂ (· + ·) (hfmom _ _) (hfmom _ _)))
  have hmemI : ∀ z, f z ∈ pairIdeal X i j ↔ z ∈ pairIdeal X' i j := fun z ↦ by
    rw [← hfI]
    exact Ideal.apply_mem_of_equiv_iff (f := f.toRingEquiv)
  have hmemS : ∀ z, f z ∈ pairInvariants X i j ↔ z ∈ pairInvariants X' i j := fun z ↦ by
    rw [mem_pairInvariants, mem_pairInvariants]
    refine forall_congr' fun k ↦ forall_congr' fun g ↦ ?_
    show (X.action (i k)).act g ((X.action (j k)).act g (f z)) = f z ↔ _
    rw [← hfact, ← hfact, f.injective.eq_iff]
    rfl
  let φ : pairInvariants X' i j →ₐ[ℂ] pairInvariants X i j :=
    (f.toAlgHom.comp (Subalgebra.val _)).codRestrict _ fun z ↦ (hmemS _).2 z.2
  have hφ : Function.Surjective φ := fun z ↦
    ⟨⟨f.symm z.1, (hmemS _).1 (by rw [f.apply_symm_apply]; exact z.2)⟩,
      Subtype.ext (f.apply_symm_apply _)⟩
  refine ⟨π.comp φ, ⟨hπ.isInvariantQuotient.1.comp hφ, fun x ↦
    (hπ.isInvariantQuotient.2 (φ x)).trans (hmemI x.1)⟩, fun x y ↦ ?_, fun b g x ↦ ?_,
    fun b ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket (φ x) (φ y)
    obtain ⟨r, rfl⟩ := hφ r
    exact ⟨r, f.injective (hr.trans (hf _ _).symm), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act b g (φ x)
    obtain ⟨r, rfl⟩ := hφ r
    exact ⟨r, f.injective (hr.trans (hfact _ g _).symm), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment b ξ
    obtain ⟨r, rfl⟩ := hφ r
    exact ⟨r, f.injective (hr.trans (hfmom _ ξ).symm), hr'⟩

/-- The pairs of a reduction may be relabelled. -/
theorem IsReduction.comp_equiv {α β κ l : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}
    {i j : κ → α} {e : β → α} {Z : HamiltonianAlgebra fun _ : β ↦ G}
    (h : IsReduction X i j e Z) (ε : l ≃ κ) : IsReduction X (i ∘ ε) (j ∘ ε) e Z := by
  have hS : pairInvariants X (i ∘ ε) (j ∘ ε) = pairInvariants X i j :=
    ε.surjective.iInf_comp fun k ↦
      ⨅ g : G.Point, AlgHom.equalizer (pairAct X i j k g) (AlgHom.id ℂ X.carrier)
  have hI : pairIdeal X (i ∘ ε) (j ∘ ε) = pairIdeal X i j :=
    congrArg Ideal.span (Set.ext fun x ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨(ε p.1, p.2), hp⟩, fun ⟨p, hp⟩ ↦ ⟨(ε.symm p.1, p.2), by simpa using hp⟩⟩)
  obtain ⟨π, hπ⟩ := h
  let φ := Subalgebra.equivOfEq _ _ hS
  refine ⟨π.comp φ.toAlgHom, hI ▸ hπ.isInvariantQuotient.comp φ fun _ ↦ Iff.rfl, fun x y ↦ ?_,
    fun b g x ↦ ?_, fun b ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket (φ x) (φ y)
    exact ⟨φ.symm r, hr, (congrArg π (φ.apply_symm_apply r)).trans hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act b g (φ x)
    exact ⟨φ.symm r, hr, (congrArg π (φ.apply_symm_apply r)).trans hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment b ξ
    exact ⟨φ.symm r, hr, (congrArg π (φ.apply_symm_apply r)).trans hr'⟩

/-- Reducing along no pair relabels the algebra. -/
theorem isReduction_isEmpty {α β κ : Type} [IsEmpty κ] (X : HamiltonianAlgebra fun _ : α ↦ G)
    (i j : κ → α) (σ : β ≃ α) : IsReduction X i j σ (X.reindex σ) := by
  have hI : pairIdeal X i j = ⊥ := by simp [pairIdeal, Set.range_eq_empty]
  have hmem : ∀ x, x ∈ pairInvariants X i j := fun x ↦
    mem_pairInvariants.2 fun k ↦ isEmptyElim k
  exact ⟨(pairInvariants X i j).val,
    ⟨fun x ↦ ⟨⟨x, hmem x⟩, rfl⟩, fun x ↦ by rw [hI]; exact Iff.rfl⟩,
    fun x y ↦ ⟨⟨_, hmem _⟩, rfl, rfl⟩, fun b g x ↦ ⟨⟨_, hmem _⟩, rfl, rfl⟩,
    fun b ξ ↦ ⟨⟨_, hmem _⟩, rfl, rfl⟩⟩

section Ideal

variable {X : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α}

/-- A factor outside the pairs preserves their moment ideal. -/
theorem act_mem_pairIdeal {a : α} (ha : ∀ k, a ≠ i k ∧ a ≠ j k) (g : G.Point) {x : X.carrier}
    (hx : x ∈ pairIdeal X i j) : (X.action a).act g x ∈ pairIdeal X i j := by
  have : pairIdeal X i j ≤ (pairIdeal X i j).comap ((X.action a).act g) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨k, ξ⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_add, X.act_comoment _ _ (ha k).1,
      X.act_comoment _ _ (ha k).2]
    exact Ideal.subset_span ⟨(k, ξ), rfl⟩
  exact this hx

variable [Algebra.Smooth ℂ G.functions]

/-- A pair invariant brackets the moment ideal into itself. -/
theorem bracket_mem_pairIdeal (hij : Function.Injective (Sum.elim i j)) {f : X.carrier}
    (hf : f ∈ pairInvariants X i j) {x : X.carrier} (hx : x ∈ pairIdeal X i j) :
    X.poisson.bracket f x ∈ pairIdeal X i j := by
  refine X.poisson.bracket_mem_span ?_ hx
  rintro _ ⟨⟨k, ξ⟩, rfl⟩
  obtain ⟨d, hd, hdm⟩ := exists_pairAction X hij k
  show X.poisson.bracket f ((X.action (i k)).comoment ξ + (X.action (j k)).comoment ξ) ∈ _
  rw [← hdm, X.poisson.bracket_swap, d.bracket_comoment_eq_infinitesimal,
    infinitesimal_of_mem_invariants _ (HamiltonianAction.isPointDerivation_toForm ξ)
      (d.mem_invariants fun g ↦ by rw [hd]; exact mem_pairInvariants.mp hf k g), neg_zero]
  exact Ideal.zero_mem _

/-- The moment ideal of pairs is closed under the bracket: the zero fibre is coisotropic. -/
theorem bracket_mem_pairIdeal_of_mem (hij : Function.Injective (Sum.elim i j)) {x y : X.carrier}
    (hx : x ∈ pairIdeal X i j) (hy : y ∈ pairIdeal X i j) :
    X.poisson.bracket x y ∈ pairIdeal X i j := by
  have hgen : ∀ k ξ, ∀ z ∈ pairIdeal X i j, X.poisson.bracket
      ((X.action (i k)).comoment ξ + (X.action (j k)).comoment ξ) z ∈ pairIdeal X i j := by
    intro k ξ z hz
    refine X.poisson.bracket_mem_span ?_ hz
    rintro _ ⟨⟨l, η⟩, rfl⟩
    obtain ⟨d, hd, hdm⟩ := exists_pairAction X hij k
    rw [← hdm]
    rcases eq_or_ne k l with rfl | hkl
    · show X.poisson.bracket (d.comoment ξ)
        ((X.action (i k)).comoment η + (X.action (j k)).comoment η) ∈ _
      rw [← hdm, ← d.comoment_lie, hdm]
      exact Ideal.subset_span ⟨(k, _), rfl⟩
    · obtain ⟨d', hd', hdm'⟩ := exists_pairAction X hij l
      show X.poisson.bracket (d.comoment ξ)
        ((X.action (i l)).comoment η + (X.action (j l)).comoment η) ∈ _
      rw [← hdm', d.bracket_comoment_eq_infinitesimal, infinitesimal_of_mem_invariants _
        (HamiltonianAction.isPointDerivation_toForm ξ) (d.mem_invariants fun g ↦ ?_)]
      · exact Ideal.zero_mem _
      · have hi : i k ≠ i l := hij.ne fun e : Sum.inl k = Sum.inl l ↦ hkl (Sum.inl_injective e)
        have hj : j k ≠ j l := hij.ne fun e : Sum.inr k = Sum.inr l ↦ hkl (Sum.inr_injective e)
        have hi' : i k ≠ j l := hij.ne (Sum.inl_ne_inr (a := k) (b := l))
        have hj' : j k ≠ i l := hij.ne (Sum.inr_ne_inl (a := l) (b := k))
        rw [hd, hdm', pairAct, AlgHom.comp_apply, map_add, X.act_comoment _ _ hj',
          X.act_comoment _ _ hj, map_add, X.act_comoment _ _ hi, X.act_comoment _ _ hi']
  rw [X.poisson.bracket_swap]
  refine neg_mem (X.poisson.bracket_mem_span ?_ hx)
  rintro _ ⟨⟨k, ξ⟩, rfl⟩
  show X.poisson.bracket y ((X.action (i k)).comoment ξ + (X.action (j k)).comoment ξ) ∈ _
  rw [X.poisson.bracket_swap]
  exact neg_mem (hgen k ξ y hy)

/-- Reductions exist. -/
theorem exists_isReduction {e : β → α} (he : Function.Injective (Sum.elim e (Sum.elim i j))) :
    ∃ Z, IsReduction X i j e Z := by
  have hij := injective_pairs he
  let S := pairInvariants X i j
  let K : Ideal S := (pairIdeal X i j).comap S.val
  let π : S →ₐ[ℂ] S ⧸ K := Ideal.Quotient.mkₐ ℂ K
  have hπ : ∀ x : S, π x = 0 ↔ (x : X.carrier) ∈ pairIdeal X i j := fun x ↦
    Ideal.Quotient.eq_zero_iff_mem
  have hbr : ∀ x y : S, X.poisson.bracket (x : X.carrier) y ∈ S := fun x y ↦
    bracket_mem_pairInvariants x.2 y.2
  obtain ⟨Q, hQ⟩ := X.poisson.exists_mapOfSurjective S (fun a ha b hb ↦ hbr ⟨a, ha⟩ ⟨b, hb⟩) π
    Ideal.Quotient.mk_surjective fun a b hb ↦
      (hπ _).mpr (bracket_mem_pairIdeal hij a.2 ((hπ b).mp hb))
  have hQ' : ∀ x y r : S, (r : X.carrier) = X.poisson.bracket x y →
      Q.bracket (Ideal.Quotient.mk K x) (Ideal.Quotient.mk K y) = Ideal.Quotient.mk K r :=
    fun x y r hr ↦ (hQ x y).trans (congrArg π (Subtype.ext hr.symm))
  have hc := fun b ↦ exists_subquotientAction (X.action (e b)) S
    (fun g x hx ↦ act_mem_pairInvariants (leg_ne he b) g hx) hbr
    (comoment_mem_pairInvariants (leg_ne he b)) K
    (fun g x hx ↦ act_mem_pairIdeal (leg_ne he b) g hx) Q hQ'
  choose c hc hn using hc
  have heb : Function.Injective e := he.comp Sum.inl_injective
  refine ⟨{
    carrier := S ⧸ K
    poisson := Q
    action := c
    act_comm := fun b b' hb g h u ↦ ?_
    act_comoment := fun b b' hb g ξ ↦ ?_ }, π, ⟨Ideal.Quotient.mk_surjective, hπ⟩,
      fun x y ↦ ⟨⟨_, hbr x y⟩, rfl, (hQ x y).symm⟩,
      fun b g x ↦ ⟨_, rfl, (hc b g x).symm⟩, fun b ξ ↦ ⟨_, rfl, (hn b ξ).symm⟩⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [hc, hc, hc, hc]
    exact congrArg _ (Subtype.ext (X.act_comm _ _ (heb.ne hb) g h x))
  · rw [hn, hc]
    exact congrArg _ (Subtype.ext (X.act_comoment _ _ (heb.ne hb) g ξ))

/-- A reduction of a finitely generated algebra is finitely generated. -/
theorem IsReduction.finiteType [Finite κ] [Algebra.FiniteType ℂ X.carrier]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (hij : Function.Injective (Sum.elim i j)) {e : β → α} {Z : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsReduction X i j e Z) : Algebra.FiniteType ℂ Z.carrier :=
  haveI := (Subalgebra.fg_iff_finiteType _).mp (fg_pairInvariants (X := X) hμ hij)
  let ⟨π, hπ⟩ := hZ
  Algebra.FiniteType.of_surjective π hπ.isInvariantQuotient.1

end Ideal

end FurtherTheory.GinzburgKazhdan
