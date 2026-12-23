/-
Contraction of pairs of factors of a Hamiltonian algebra through the reduced zero locus.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface
import Canon.Lemmas.InvariantTheory.Comodule.InvariantQuotient

/-!
# Contractions

For a Hamiltonian algebra `X` of `G^α` and pairs `(i k, j k)` of factors, a contraction of `X`
along the pairs is the reduction of the reduced zero locus of the diagonal moment maps of the
pairs by the diagonal copies of `G`, with the factors `e b` left.  Composition of Hamiltonian
varieties is the contraction of a product, and gluing a surface to itself is a contraction too.

## Main definitions

* `GarsideBaxter.MooreTachikawa.pairIdeal X i j`: the ideal of the moment maps of the pairs.
* `GarsideBaxter.MooreTachikawa.pairInvariants X i j`: the functions fixed by the diagonal copies.
* `GarsideBaxter.MooreTachikawa.IsContraction X i j e Z`: `Z` is the contraction.

## Main results

* `GarsideBaxter.MooreTachikawa.IsContraction.isomorphic`: contractions are unique.
* `GarsideBaxter.MooreTachikawa.IsContraction.of_isomorphic_source`: contractions respect
  isomorphisms.
-/

noncomputable section

open RightComodule
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α α' β β' κ : Type}

/-- The ideal of the components of the diagonal moment maps of the pairs `(i k, j k)`. -/
def pairIdeal (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) : Ideal X.carrier :=
  Ideal.span (Set.range fun p : κ × G.LieAlg ↦
    (X.action (i p.1)).comoment p.2 + (X.action (j p.1)).comoment p.2)

/-- A point of the diagonal copy of the group of a pair acts. -/
def pairAct (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) (k : κ) (g : G.Point) :
    X.carrier →ₐ[ℂ] X.carrier :=
  ((X.action (i k)).act g).comp ((X.action (j k)).act g)

/-- The functions fixed by the diagonal copies of the groups of the pairs. -/
def pairInvariants (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) :
    Subalgebra ℂ X.carrier :=
  ⨅ (k : κ) (g : G.Point), AlgHom.equalizer (pairAct X i j k g) (AlgHom.id ℂ X.carrier)

/-- A function is a pair invariant exactly when all points of all pairs fix it. -/
theorem mem_pairInvariants {X : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α}
    {z : X.carrier} : z ∈ pairInvariants X i j ↔ ∀ k g, pairAct X i j k g z = z := by
  simp [pairInvariants, Algebra.mem_iInf]

/-- The map `π` presents `Z` as the contraction of `X` along the pairs `(i k, j k)`, the factor
`b` of `Z` being the factor `e b` of `X`. -/
structure IsContractionMap (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) (e : β → α)
    (Z : HamiltonianAlgebra fun _ : β ↦ G) (π : pairInvariants X i j →ₐ[ℂ] Z.carrier) : Prop where
  /-- The quotient by the radical of the ideal of the pairs. -/
  isInvariantQuotient : IsInvariantQuotient (pairInvariants X i j) (pairIdeal X i j).radical π
  /-- The bracket of invariants is invariant and descends. -/
  bracket : ∀ x y, ∃ r : pairInvariants X i j,
    (r : X.carrier) = X.poisson.bracket x.1 y.1 ∧ π r = Z.poisson.bracket (π x) (π y)
  /-- The remaining actions preserve invariants and descend. -/
  act : ∀ b g x, ∃ r : pairInvariants X i j,
    (r : X.carrier) = (X.action (e b)).act g x.1 ∧ π r = (Z.action b).act g (π x)
  /-- The remaining comoment maps are invariant and descend. -/
  comoment : ∀ b ξ, ∃ r : pairInvariants X i j,
    (r : X.carrier) = (X.action (e b)).comoment ξ ∧ π r = (Z.action b).comoment ξ

/-- The Hamiltonian algebra `Z` is the contraction of `X` along the pairs `(i k, j k)`, with the
factor `b` of `Z` at the factor `e b` of `X`. -/
def IsContraction (X : HamiltonianAlgebra fun _ : α ↦ G) (i j : κ → α) (e : β → α)
    (Z : HamiltonianAlgebra fun _ : β ↦ G) : Prop :=
  ∃ π : pairInvariants X i j →ₐ[ℂ] Z.carrier, IsContractionMap X i j e Z π

/-- The pairs and the remaining factors exhaust the factors without repetition. -/
def IsPairing (i j : κ → α) (e : β → α) : Prop :=
  Function.Bijective (Sum.elim e (Sum.elim i j))

variable {X : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α} {e : β → α}

/-- The identity is an isomorphism of Hamiltonian algebras. -/
theorem isomorphic_refl {ι : Type} {H : ι → ComplexAlgebraicGroup} (Y : HamiltonianAlgebra H) :
    Y.Isomorphic Y :=
  isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The inverse of an isomorphism of Hamiltonian algebras. -/
theorem isomorphic_symm {ι : Type} {H : ι → ComplexAlgebraicGroup} {Y Y' : HamiltonianAlgebra H}
    (h : Y.Isomorphic Y') : Y'.Isomorphic Y := by
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 h
  refine isomorphic_iff.2
    ⟨f.symm, fun a b ↦ f.injective ?_, fun i g a ↦ f.injective ?_, fun i ξ ↦ f.injective ?_⟩
  · rw [hf, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply]
  · rw [hact, f.apply_symm_apply, f.apply_symm_apply]
  · rw [hmom, f.apply_symm_apply]

/-- The composite of two isomorphisms of Hamiltonian algebras. -/
theorem isomorphic_trans {ι : Type} {H : ι → ComplexAlgebraicGroup}
    {Y Y' Y'' : HamiltonianAlgebra H} (h : Y.Isomorphic Y') (h' : Y'.Isomorphic Y'') :
    Y.Isomorphic Y'' := by
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 h
  obtain ⟨f', hf', hact', hmom'⟩ := isomorphic_iff.1 h'
  exact isomorphic_iff.2 ⟨f.trans f', fun a b ↦ (congrArg f' (hf a b)).trans (hf' _ _),
    fun i g a ↦ (congrArg f' (hact i g a)).trans (hact' i g _),
    fun i ξ ↦ (congrArg f' (hmom i ξ)).trans (hmom' i ξ)⟩

/-- Contractions are unique up to isomorphism. -/
theorem IsContraction.isomorphic {Z Z' : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsContraction X i j e Z) (hZ' : IsContraction X i j e Z') : Z.Isomorphic Z' := by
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

/-- A contraction of an isomorphic algebra, up to isomorphism. -/
theorem IsContraction.of_isomorphic {Z Z' : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsContraction X i j e Z) (h : Z.Isomorphic Z') : IsContraction X i j e Z' := by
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

/-- Contracting a relabelled algebra. -/
theorem isContraction_reindex_iff (σ : α' ≃ α) {i j : κ → α'} {e : β → α'}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} :
    IsContraction (X.reindex σ) i j e Z ↔ IsContraction X (σ ∘ i) (σ ∘ j) (σ ∘ e) Z :=
  ⟨fun ⟨π, h⟩ ↦ ⟨π, ⟨h.1, h.2, h.3, h.4⟩⟩, fun ⟨π, h⟩ ↦ ⟨π, ⟨h.1, h.2, h.3, h.4⟩⟩⟩

/-- Relabelling a contraction. -/
theorem IsContraction.reindex {Z : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsContraction X i j e Z) (τ : β' ≃ β) :
    IsContraction X i j (e ∘ τ) (Z.reindex τ) := by
  obtain ⟨π, h⟩ := hZ
  exact ⟨π, ⟨h.1, h.2, fun b ↦ h.3 (τ b), fun b ↦ h.4 (τ b)⟩⟩

/-- A contraction is one of every isomorphic algebra along the same pairs. -/
theorem IsContraction.of_isomorphic_source {X X' : HamiltonianAlgebra fun _ : α ↦ G}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} {i j : κ → α} {e : β → α}
    (h : IsContraction X i j e Z) (hX : X'.Isomorphic X) : IsContraction X' i j e Z := by
  obtain ⟨f, hf, hfact, hfmom⟩ := isomorphic_iff.1 hX
  obtain ⟨π, hπ⟩ := h
  have hfI : (pairIdeal X' i j).map f.toRingEquiv.toRingHom = pairIdeal X i j := by
    rw [pairIdeal, pairIdeal, Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun v ↦ Ideal.span (Set.range v)) (funext fun p ↦
      (map_add f _ _).trans (congrArg₂ (· + ·) (hfmom _ _) (hfmom _ _)))
  have hmemI : ∀ z, f z ∈ (pairIdeal X i j).radical ↔ z ∈ (pairIdeal X' i j).radical := fun z ↦
    exists_congr fun n ↦ by
      rw [← map_pow, ← hfI]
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

/-- The pairs of a contraction may be relabelled. -/
theorem IsContraction.comp_equiv {α β κ l : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}
    {i j : κ → α} {e : β → α} {Z : HamiltonianAlgebra fun _ : β ↦ G}
    (h : IsContraction X i j e Z) (ε : l ≃ κ) : IsContraction X (i ∘ ε) (j ∘ ε) e Z := by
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

/-- Contracting no pair of a reduced algebra relabels it. -/
theorem isContraction_isEmpty {α β κ : Type} [IsEmpty κ]
    (X : HamiltonianAlgebra fun _ : α ↦ G) [IsReduced X.carrier] (i j : κ → α) (σ : β ≃ α) :
    IsContraction X i j σ (X.reindex σ) := by
  have hI : pairIdeal X i j = ⊥ := by simp [pairIdeal, Set.range_eq_empty]
  have hmem : ∀ x, x ∈ pairInvariants X i j := fun x ↦
    mem_pairInvariants.2 fun k ↦ isEmptyElim k
  refine ⟨(pairInvariants X i j).val, ⟨fun x ↦ ⟨⟨x, hmem x⟩, rfl⟩, fun x ↦ ?_⟩,
    fun x y ↦ ⟨⟨_, hmem _⟩, rfl, rfl⟩, fun b g x ↦ ⟨⟨_, hmem _⟩, rfl, rfl⟩,
    fun b ξ ↦ ⟨⟨_, hmem _⟩, rfl, rfl⟩⟩
  rw [hI]
  exact ⟨fun h ↦ (show (x : X.carrier) = 0 from h) ▸ zero_mem _,
    fun ⟨n, hn⟩ ↦ show (x : X.carrier) = 0 from IsReduced.eq_zero _ ⟨n, hn⟩⟩


end GarsideBaxter.MooreTachikawa
